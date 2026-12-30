module

public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverAsm.Model.Segments.SameRun
public import ProverAsm.Model.Segments.Stale.Runs
import ProverAsm.Heavy

/-!
# The run with segments against the serial observation of the run

From the serial walk of `execute_once` (`SerialRun`), with unwritten reads or without them:

- **`run_same`**: each run of `execute_once` on this input, with segments or without them, ends as the serial walk with the same steps (`SameEnd`), and its pages cover the cells and are at
  least the serial walk's;
- **`run_no_error`**: `segments::run` does not return an error; `walk_no_error`: nor does the serial walk.

Past an unwritten read the statement's executor fails, so the proofs go by the walk itself (`Stale.loops_alike`, `Stale.loops_halts`).
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError page)
open ProverAsm.Model.Segments (Walk Loops execInterp execDriver segMachine startMem run0 RunSteps SameEnd)
open ProverAsm.Model.Trace (Emit)

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}

/-- The serial walk as a run without segments. -/
theorem SerialRun.steps (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) :
    RunSteps GPow (onePlan program) x.prog 1 false (x.input.word0, x.input.word1) y es :=
  ProverAsm.Model.Segments.runSteps_of_walk (prog_size hv hsp).2.2 h.start (ProverAsm.Model.Segments.startMem_facts h.frame h.start).1.1 h.walk h.rows 1

/-- What the walk's theorems need of the start. -/
private theorem SerialRun.good (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) :
    (onePlan program).prog.size + 1 < ProverAsm.Model.Execute.maxIndex ∧ ProverAsm.Model.Segments.Stale.Good m ∧ m.g.Inv ∧ ProverAsm.Model.Segments.Stale.RunOk (run0 (onePlan program)) ∧
      Nonempty Exec.Ctx := by
  have h1 := (prog_size hv hsp).2.2
  obtain ⟨hG, hI, hR⟩ := ProverAsm.Model.Segments.Stale.start_good h1 h.frame h.start
  refine ⟨?_, hG, hI, hR, ?_⟩
  · have h2 : ProverAsm.Model.Execute.maxIndex = 2 ^ 30 := rfl
    omega
  · obtain ⟨hgood, henc, -⟩ := hsp.context hv
    obtain ⟨C, -⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
    exact ⟨C⟩

/-- **Each run on this input ends as the serial walk, with its steps**, but for the memory's pages (and its links and table); an unwritten read is in the list at its place. -/
theorem run_same (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es)
    {threads : Nat} {segments : Bool} (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') :
    SameEnd y y' ∧ es' = es ∧ y.1.pages ≤ y'.1.pages ∧ y'.1.used ≤ y'.1.pages * page := by
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := h.good hv hsp
  have ht : y.1.Tight := ProverAsm.Model.Segments.reaches_pres ProverAsm.Model.Segments.mem_tight_preserves (ProverAsm.Model.Segments.walk_reaches h.walk)
    (ProverAsm.Model.Segments.startMem_tight h.start)
  obtain ⟨m', hm', hrun⟩ := h'
  obtain rfl : m = m' := Except.ok.inj (h.start.symm.trans hm')
  cases segments with
  | false =>
    obtain ⟨⟨b, hw⟩, he⟩ := hrun
    have hW := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))
    rw [hw] at hW
    cases ProverAsm.Model.Segments.Walk.det hW h.walk
    obtain ⟨m', hm', -, he'⟩ := h.steps hv hsp
    obtain rfl : m = m' := Except.ok.inj (h.start.symm.trans hm')
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, he.trans he'.symm, le_rfl,
      (ProverAsm.Model.Segments.Stale.reaches_good (ProverAsm.Model.Segments.walk_reaches h.walk) hG).cover⟩
  | true =>
    obtain ⟨rows, hrows, rfl⟩ := hrun
    obtain ⟨z, h1, h2, h3⟩ := ProverAsm.Model.Segments.Stale.loops_alike hsz x.prog C hrows (ProverAsm.Model.Segments.Stale.Alike.refl hG hI) hR
    obtain ⟨h4, h5⟩ := ProverAsm.Model.Segments.Stale.ReachRows.walkRows h1 h3
    cases ProverAsm.Model.Segments.Walk.det h4 h.walk
    obtain ⟨hS, he⟩ := h2
    have hcov := hS.goodN.cover
    refine ⟨⟨hS.cells.symm, hS.used.symm, hS.counts.symm, ?_, by rw [he], by rw [he], by rw [he]⟩, ?_, ht.le (hS.used ▸ hcov), hcov⟩
    · rw [hS.reads, Array.empty_append]
    · exact ProverAsm.Model.Segments.WalkRows.det (ProverAsm.Model.Segments.WalkRows.map (·.emit) h5) h.rows

/-- **`segments::run` returns no error on this input.** -/
theorem run_no_error (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es)
    {threads : Nat} {err : ExecError} : ¬ Loops (execDriver (onePlan program)) (segMachine (onePlan program)) threads (m, run0 (onePlan program), #[]) (.error err) := fun h' ↦ by
  obtain ⟨hsz, hG, hI, hR, ⟨C⟩⟩ := h.good hv hsp
  exact ProverAsm.Model.Segments.Stale.loops_halts hsz x.prog C h' hG hI hR h.walk

/-- **The serial walk returns no error on this input**, with unwritten reads or without them. -/
theorem walk_no_error (h : SerialRun x program m y es) {err : ExecError} : ¬ Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.error err) :=
  fun h' ↦ by cases ProverAsm.Model.Segments.Walk.det h.walk h'

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.run_same
#guard_axioms ProverAsm.Contract.Prove.run_no_error
