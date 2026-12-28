module

public import ProverAsm.Contract.Prove.SegSerial
public import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# A run with an unwritten read gives no proof

- **`run_reads`**: a run of `execute_once`, with segments or without them, on any number of threads, has an unwritten read exactly where the serial walk has one;
- **`refused_of_reads`**: `prove_execution` refuses such a run.

These say nothing of which cells the list holds: `leanvm_prover_prove` returns a status without the list (`shim/src/lib.rs:663`).
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Walk Loops LoopsRows execDriver segMachine run0 toExecution RunSteps)
open ProverAsm.Model.Trace (Emit)

public section

/-- The rows of a run with segments come with the run. -/
theorem loops_of_rows {T : Type} [ProverAsm.Model.Execute.GPowTable T] [ProverAsm.Model.Segments.SharedGPowTable T] {plan : ProverAsm.Model.Execute.Plan} {prog : LeanIsaProgram}
    {threads : Nat} {s y : WalkState T} {rows : List ProverAsm.Model.Trace.CountRow} (h : LoopsRows plan prog threads s y rows) :
    Loops (execDriver plan) (segMachine plan) threads s (.ok (some y)) := by
  induction h with
  | done hw _ => exact .done hw
  | brk hw _ hq _ => exact .brk hw ⟨_, hq, rfl⟩
  | cont hw _ hq _ _ ih => exact .cont hw ⟨_, hq, rfl⟩ ih
  | dispatch hw _ hq _ hd _ _ _ ih => exact .cont hw ⟨_, hq, _, hd, rfl⟩ ih

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}

/-- **A run on this input has an unwritten read exactly where the serial walk has one**, with segments or without them, on each number of threads. -/
theorem run_reads (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es)
    {threads : Nat} {segments : Bool} (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') :
    y'.1.unwrittenReads = #[] ↔ y.1.unwrittenReads = #[] := by
  refine ⟨fun h0' ↦ ?_, fun h0 ↦ (run_same hv hsp h h0 h').1.reads.trans h0⟩
  obtain ⟨m', hm', hrun⟩ := h'
  obtain rfl : m = m' := Except.ok.inj (h.start.symm.trans hm')
  cases segments with
  | false =>
    obtain ⟨⟨b, hw⟩, -⟩ := hrun
    have hW := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (run0 (onePlan program))
    rw [hw] at hW
    cases ProverAsm.Model.Segments.Walk.det hW h.walk
    exact h0'
  | true =>
    obtain ⟨rows, hrows, -⟩ := hrun
    obtain ⟨hgood, henc, hwit, -, -, -⟩ := hsp.context hv
    have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
    obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
    obtain ⟨hP, hS, hmf⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hw hC
    have hseg : ProverAsm.Model.Segments.ExecuteAsSeg GPow (onePlan program) (segMachine (onePlan program)) threads program.decoded.witness
        (x.input.word0, x.input.word1) (.ok (toExecution y')) := by
      refine ⟨.ok (some (toExecution y')), ?_, rfl⟩
      unfold ProverAsm.Model.Segments.ExecuteOnceSeg
      rw [ite_eq_right (Nat.not_le.2 h.frame), ite_eq_right (by rw [ProverAsm.Model.Execute.givenTwice_eq_false hw]; exact Bool.false_ne_true), h.start]
      exact ⟨_, loops_of_rows hrows, rfl⟩
    have hsim := ProverAsm.Model.Segments.executeAsSeg_simE (pi := x.input) hv.1 hC hP hS hmf hw
      (ProverAsm.Model.Segments.dispatchSoundRel_segMachine (T := GPow) (ProverAsm.Model.Execute.arms GPow)
        (le_trans (prog_size hv hsp).2.2 (Nat.pow_le_pow_right (by decide) (by decide)))) hseg
    rcases hex : Exec.execute x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) with e | t
    · rw [hex] at hsim
      rcases hsim with ⟨_, h1, -⟩ | ⟨-, _, h1, h2⟩
      · cases h1
      · cases h1
        exact absurd h0' h2
    · obtain ⟨σf, hall⟩ := ProverAsm.Model.Segments.runs_end hv.1 hC hP hS hmf hex h.start
      exact (hall (h.steps hv hsp)).1.1.mem.reads

/-- **`prove_execution` refuses a run with an unwritten read**: no proof. -/
theorem refused_of_reads {T : ProverAsm.Model.Orch.Types} (C : ProverAsm.Model.Orch.Callees T) (p : T.Program) {e : ProverAsm.Model.Orch.Execution T} (ks : ProverAsm.Model.Orch.Blocks)
    (input : E × E) (ρ : Nat) (h : e.unconstrainedReads ≠ []) :
    ProverAsm.Model.Orch.proveExecution C p e ks input ρ = .error (.unconstrainedReads e.unconstrainedReads) := by
  unfold ProverAsm.Model.Orch.proveExecution
  rw [ite_eq_left (by simpa using h)]

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.run_reads
#guard_axioms ProverAsm.Contract.Prove.refused_of_reads
