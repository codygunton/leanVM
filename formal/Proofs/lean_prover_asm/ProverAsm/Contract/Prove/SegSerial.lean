module

public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverAsm.Model.Segments.SameRun
public import ProverAsm.Model.Execute.ErrSim
import ProverAsm.Heavy

/-!
# The run with segments against the serial observation of the run

From the serial walk of `execute_once` (`SerialRun`) that ends without an unwritten read:

- `exec_of_serial`: the statement's executor halts;
- **`run_same`**: each run of `execute_once` on this input, with segments or without them, ends as the serial walk with the same steps (`SameEnd`), and its pages cover the cells and are at
  least the serial walk's;
- **`run_no_error`**: `segments::run` does not return an error; `walk_no_error`: nor does the serial walk.

`h0`, no unwritten read: past an unwritten read the statement's executor fails, and the model's relation to it says nothing.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError page executeOnce)
open ProverAsm.Model.Segments (Walk Loops execInterp execDriver segMachine startMem initMem run0 toExecution RunSteps SameEnd)
open ProverAsm.Model.Trace (Emit)

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}

/-- The serial walk as a run without segments. -/
theorem SerialRun.steps (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) :
    RunSteps GPow (onePlan program) x.prog 1 false (x.input.word0, x.input.word1) y es :=
  ProverAsm.Model.Segments.runSteps_of_walk (prog_size hv hsp).2.2 h.start (ProverAsm.Model.Segments.startMem_facts h.frame h.start).1.1 h.walk h.rows 1

/-- **The statement's executor halts** where the serial walk halts without an unwritten read. -/
theorem exec_of_serial (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (h0 : y.1.unwrittenReads = #[]) :
    ∃ t, Exec.execute x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) = .ok t := by
  obtain ⟨hgood, henc, hwit, -, -, -⟩ := hsp.context hv
  have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hw hC
  -- the model's `execute_once` gives the walk's end
  have hone : executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .ok (toExecution y) := by
    have hwalk : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) = .ok (false, y) := by
      have h1 := ProverAsm.Model.Segments.Walk.det (ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))) h.walk
      rcases hw : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) with e | ⟨b, m', r', ks'⟩ <;> rw [hw] at h1
      · cases h1
      · cases h1
        rfl
    have hm := h.start
    unfold startMem at hm
    rcases e0 : (initMem GPow (onePlan program)).put 0 x.input.word0 with e | m1
    · rw [e0] at hm; cases hm
    rw [e0] at hm
    change Except.mapError _ (m1.put 1 x.input.word1) = _ at hm
    unfold executeOnce
    rw [ite_eq_right (Nat.not_le.2 h.frame), ite_eq_right (by rw [ProverAsm.Model.Execute.givenTwice_eq_false hw]; exact Bool.false_ne_true)]
    unfold initMem at e0
    simp only [e0]
    show (Except.mapError _ (m1.put 1 x.input.word1) >>= _) = _
    rw [hm]
    show (ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) >>= _) = _
    rw [hwalk]
    rfl
  have hsim := ProverAsm.Model.Execute.executeOnce_simE (T := GPow) (pi := x.input) hv.1 hC hP hS hmf hw
  rw [hone] at hsim
  rcases hex : Exec.execute x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) with e | t
  · rw [hex] at hsim
    rcases hsim with ⟨_, h1, -⟩ | ⟨-, _, h1, h2⟩
    · cases h1
    · cases h1
      exact absurd h0 h2
  · exact ⟨t, rfl⟩

/-- **Each run on this input ends as the serial walk, with its steps**, but for the memory's pages (and its links and table). -/
theorem run_same (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (h0 : y.1.unwrittenReads = #[])
    {threads : Nat} {segments : Bool} (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') :
    SameEnd y y' ∧ es' = es ∧ y.1.pages ≤ y'.1.pages ∧ y'.1.used ≤ y'.1.pages * page := by
  obtain ⟨hgood, henc, hwit, -, -, -⟩ := hsp.context hv
  have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hw hC
  obtain ⟨t, hex⟩ := exec_of_serial hv hsp h h0
  obtain ⟨h1, h2⟩ := (h.steps hv hsp).same hv.1 hC hP hS hmf hex h'
  obtain ⟨σf, hall⟩ := ProverAsm.Model.Segments.runs_end hv.1 hC hP hS hmf hex h.start
  have hcov := (hall h').1.1.mem.pages
  have ht : y.1.Tight := ProverAsm.Model.Segments.reaches_pres ProverAsm.Model.Segments.mem_tight_preserves (ProverAsm.Model.Segments.walk_reaches h.walk)
    (ProverAsm.Model.Segments.startMem_tight h.start)
  exact ⟨h1, h2, ht.le (h1.used ▸ hcov), hcov⟩

/-- **`segments::run` returns no error on this input.** -/
theorem run_no_error (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (h0 : y.1.unwrittenReads = #[])
    {threads : Nat} {err : ExecError} : ¬ Loops (execDriver (onePlan program)) (segMachine (onePlan program)) threads (m, run0 (onePlan program), #[]) (.error err) := by
  obtain ⟨hgood, henc, hwit, -, -, -⟩ := hsp.context hv
  have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hw hC
  obtain ⟨t, hex⟩ := exec_of_serial hv hsp h h0
  exact ProverAsm.Model.Segments.loops_no_error hv.1 hC hP hS hmf hex h.start

/-- **The serial walk returns no error on this input**, with unwritten reads or without them. -/
theorem walk_no_error (h : SerialRun x program m y es) {err : ExecError} : ¬ Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.error err) :=
  fun h' ↦ by cases ProverAsm.Model.Segments.Walk.det h.walk h'

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.run_same
#guard_axioms ProverAsm.Contract.Prove.run_no_error
