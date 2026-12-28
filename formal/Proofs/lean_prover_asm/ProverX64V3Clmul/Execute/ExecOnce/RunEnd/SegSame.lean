module

public import ProverAsm.Contract.Prove.SegSerial
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Ranges
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.SegEnd
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the returned run is the serial observation's

- **`runExec_same`**: the run in the slot after any run of `execute_once` on this input, with segments or without them (`RunSteps`), is the recorded execution of the serial walk, with the
  pages of the machine's memory; the lanes are the serial walk's. It gives `run_post_ok`'s relation premise.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Contract.Prove
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState page)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (RunSteps toExecution)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Execute.WalkMem (runExec)

public section

/-- **The run in the slot is the serial walk's recorded execution, but for its pages** `P`, which cover the cells and are at least the serial walk's. -/
theorem runExec_same {Block : Type} {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y y' : WalkState GPow} {es es' : List Emit}
    (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (h0 : y.1.unwrittenReads = #[]) {threads : Nat} {segments : Bool}
    (h' : RunSteps GPow (onePlan program) x.prog threads segments (x.input.word0, x.input.word1) y' es') :
    let n := program.decoded.prog.length
    let P := y'.1.pages
    runExec (Block := Block) y'.1 y'.2.1.steps n y'.2.1.bytecodeCount (cntMax y'.1 y'.2.1 n) es' =
        ⟨pagedMem y P, (toExecution y).cycles, (toExecution y).memUsed, (toExecution y).unconstrainedReads.toList,
          ⟨(ProverAsm.Model.Trace.record es ⟨RowSet.new, Array.replicate n 0, Array.replicate (toExecution y).mem.len 0⟩).rows.toTables, bcCounts program y,
            1 + max ((bcCounts program y).foldl max 0) y.1.counts⟩⟩ ∧
      lanesOf y'.2.2 = ⟨y.2.2.toList⟩ ∧ y.1.pages ≤ P ∧ y.1.used ≤ P * page := by
  intro n P
  obtain ⟨hs, rfl, hp1, hp2⟩ := run_same hv hsp h h0 h'
  obtain ⟨hn, hn2, -⟩ := prog_size hv hsp
  have key : ∀ k, (onePlan program).prog.size = k → runExec (Block := Block) y.1 y.2.1.steps k y.2.1.bytecodeCount (cntMax y.1 y.2.1 k) es' =
      (let e := toExecution y
       let bcs := Array.ofFn (n := k) fun i ↦ y.2.1.bytecodeCount i.val
       ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
        ⟨(ProverAsm.Model.Trace.record es' ⟨RowSet.new, Array.replicate k 0, Array.replicate e.mem.len 0⟩).rows.toTables, bcs,
          1 + max (bcs.foldl max 0) y.1.counts⟩⟩) := by
    rintro _ rfl
    exact runExec_serial (by rw [hn, hn2]; exact Nat.two_pow_pos _) h.start h.walk h.rows
  have e := key n hn
  have e2 : cntMax y'.1 y'.2.1 n = cntMax y.1 y.2.1 n := by
    unfold cntMax
    rw [hs.counts, hs.bc]
  refine ⟨?_, by rw [hs.lanes]; rfl, hp1, hs.used ▸ hp2⟩
  have e3 := congrArg (fun r ↦ { r with mem := pagedMem y P }) e
  refine Eq.trans ?_ e3
  unfold runExec
  rw [e2, hs.cells, hs.used, hs.reads, hs.steps, hs.bc]
  rfl

#guard_axioms runExec_same

end

end ProverX64V3Clmul.Execute.ExecOnce
