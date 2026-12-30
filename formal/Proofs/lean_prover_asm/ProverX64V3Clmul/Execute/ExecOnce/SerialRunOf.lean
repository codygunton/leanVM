module

public import ProverAsm.Contract.Prove.ReplayRowsOf
public import ProverX64V3Clmul.Execute.ExecOnce.MemFull
import ProverAsm.Model.Segments.RunTrace
import ProverAsm.Model.Segments.SegEmitsTail
import ProverAsm.Heavy

/-!
# Where the serial run of `execute_once` exists

`SerialRun` says that the serial walk on the program halts. A valid input does not give this: a program can fault. The facts here are of the model alone.

- **`serial_cases`**: for each program and input, the main frame is too large, or the walk ends in an error, or there is a `SerialRun`. The start's memory never fails;
- **`serialRun_iff`**: there is a `SerialRun` exactly where the model of `execute_once` returns a run;
- **`serialRun_of_execute`**: where the statement's executor halts, there is one, with no unwritten read.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Contract.Prove
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (ExecError Mem Plan WalkState executeOnce givenTwice maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk execInterp memEmit run0 startMem toExecution)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Parameters (E)
open LeanVM.Prover (Exec.execute)

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program}

/-- **A walk that halts is a `SerialRun`**, with the steps that it passes. -/
theorem serialRun_of_walk {m : Mem GPow} {y : WalkState GPow} (hf : (onePlan program).mainFrame < maxCells)
    (hm : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m)
    (hw : Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.ok (false, y))) : ∃ es, SerialRun x program m y es :=
  have ⟨es, hes⟩ := hw.rows (memEmit (onePlan program) x.prog)
  ⟨es, hf, hm, hw, hes⟩

/-- **The serial run exists, or the run is an error**: the frame is too large, or the walk faults. -/
theorem serial_cases (x : Input) (program : ProverAsm.Model.Shim.Program) :
    maxCells ≤ (onePlan program).mainFrame ∨
      (∃ m e, startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m ∧
        Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.error e)) ∨
      ∃ m y es, SerialRun x program m y es := by
  rcases Nat.lt_or_ge (onePlan program).mainFrame maxCells with hf | hf
  swap
  · exact .inl hf
  have hm := startMem_eq (onePlan program) x.input.word0 x.input.word1
  generalize pubMem _ _ _ _ = m at hm
  have hW := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))
  rcases hw : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) with e | ⟨b, y⟩
  · rw [hw] at hW
    exact .inr (.inl ⟨m, e, hm, hW⟩)
  rw [hw] at hW
  cases b with
  | true => exact absurd hW ProverAsm.Model.Segments.never_stops
  | false =>
    obtain ⟨es, h⟩ := serialRun_of_walk hf hm hW
    exact .inr (.inr ⟨m, y, es, h⟩)

/-- **The model of `execute_once` from its start's memory**: the serial walk's end. -/
theorem executeOnce_start {plan : Plan} {w : List (String × List (List E))} {input : E × E} {m : Mem GPow} (hf : ¬ maxCells ≤ plan.mainFrame)
    (hw : givenTwice w = false) (hm : startMem GPow plan input = .ok m) :
    executeOnce GPow plan w input = (ProverAsm.Model.Execute.walk plan .never #[] m (run0 plan)).map fun y ↦ toExecution y.2 := by
  rw [ProverAsm.Model.Execute.executeOnce_bind (T := GPow) (adv := { hints := [], mainFrame := plan.mainFrame, streams := [] }) rfl hf hw, ← bind_assoc]
  change (startMem GPow plan input >>= _) = _
  rw [hm]
  change (ProverAsm.Model.Execute.walk plan .never #[] m (run0 plan) >>= _) = _
  rcases ProverAsm.Model.Execute.walk plan .never #[] m (run0 plan) with e | y <;> rfl

/-- **A serial run gives the model's result.** -/
theorem _root_.ProverAsm.Contract.Prove.SerialRun.executeOnce {m : Mem GPow} {y : WalkState GPow} {es : List Emit} (h : SerialRun x program m y es)
    (hw : givenTwice program.decoded.witness = false) :
    executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .ok (toExecution y) := by
  rw [executeOnce_start (Nat.not_le.2 h.frame) hw h.start]
  have hW := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))
  rcases hr : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) with e | ⟨b, z⟩
  · rw [hr] at hW
    cases ProverAsm.Model.Segments.Walk.det hW h.walk
  · rw [hr] at hW
    cases ProverAsm.Model.Segments.Walk.det hW h.walk
    rfl

/-- **There is a serial run exactly where the model of `execute_once` returns a run.** -/
theorem serialRun_iff (hw : givenTwice program.decoded.witness = false) :
    (∃ m y es, SerialRun x program m y es) ↔
      ∃ e, executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .ok e := by
  refine ⟨fun ⟨_, y, _, h⟩ ↦ ⟨toExecution y, h.executeOnce hw⟩, fun ⟨e, he⟩ ↦ ?_⟩
  rcases serial_cases x program with hf | ⟨m, err, hm, hW⟩ | h
  · unfold ProverAsm.Model.Execute.executeOnce at he
    simp only [hf, ↓reduceIte] at he
    cases he
  · by_cases hf : maxCells ≤ (onePlan program).mainFrame
    · unfold ProverAsm.Model.Execute.executeOnce at he
      simp only [hf, ↓reduceIte] at he
      cases he
    rw [executeOnce_start hf hw hm] at he
    have hW' := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))
    rcases hr : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (run0 (onePlan program)) with e' | z
    · rw [hr] at he
      cases he
    · rw [hr] at hW'
      cases ProverAsm.Model.Segments.Walk.det hW hW'
  · exact h

/-- **Where the statement's executor halts, the serial run exists**, with no unwritten read. -/
theorem serialRun_of_execute (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) {t : LeanVM.Semantics.Execution x.prog}
    (hex : Exec.execute x.prog x.input x.adv = .ok t) : ∃ m y es, SerialRun x program m y es ∧ y.1.unwrittenReads = #[] := by
  obtain ⟨hgood, henc, hwit, -, -, hexe⟩ := hsp.context hv
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by
    rw [hwit]
    exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hnd hC
  have h := ProverAsm.Model.Execute.executeOnce_simE (T := GPow) (pi := x.input) hv.1 hC hP hS hmf hnd
  rw [hexe.trans hex] at h
  obtain ⟨e, he, hr, -⟩ := h
  have hgt := ProverAsm.Model.Execute.givenTwice_eq_false hnd
  obtain ⟨m, y, es, hs⟩ := (serialRun_iff hgt).2 ⟨e, he⟩
  refine ⟨m, y, es, hs, ?_⟩
  cases Except.ok.inj ((hs.executeOnce hgt).symm.trans he)
  exact hr

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serial_cases
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serialRun_iff
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serialRun_of_execute
