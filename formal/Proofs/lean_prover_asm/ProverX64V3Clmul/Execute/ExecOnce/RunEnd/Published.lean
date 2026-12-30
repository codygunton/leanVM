module

public import ProverAsm.Model.Segments.Glue
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkRun
public import ProverX64V3Clmul.Execute.WalkMem.RunRecord
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the run that it returns, as the model's recorded execution

- `cntMax_eq`: the count that the machine code finds is one past the greatest of the accesses' and the bytecode counts;
- **`runExec_published`**: `runExec`, the `Execution` in the result's slot, is the execution of the walk's end state with the trace that `record` makes of its steps.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit RowSet esCnt)
open ProverX64V3Clmul.Execute.WalkMem (runExec runTables)

public section

theorem pm_list (bc : Nat → Nat) (n : Nat) : pm bc n = ((List.range n).map bc).foldl max 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ← ih]
    rfl

theorem pm_eq (bc : Nat → Nat) (n : Nat) : pm bc n = (Array.ofFn fun i : Fin n ↦ bc i.val).foldl max 0 := by
  have h : (Array.ofFn fun i : Fin n ↦ bc i.val) = ((List.range n).map bc).toArray := Array.ext (by simp) fun i h1 h2 ↦ by simp
  rw [pm_list, h, ← Array.foldl_toList]

theorem cntMax_eq (y : WalkState GPow) (n : Nat) :
    cntMax y.1 y.2.1 n = 1 + max ((Array.ofFn fun i : Fin n ↦ y.2.1.bytecodeCount i.val).foldl max 0) y.1.counts := by
  unfold cntMax
  rw [pm_eq, Nat.max_comm, Nat.add_comm]

/-- **The run in the result's slot is the recorded execution**: the steps' pcs are of the `n` instructions and their cells in the memory, no count reaches `2^32`. -/
theorem runExec_published {Block : Type} {y : WalkState GPow} {es : List Emit} {n : Nat}
    (hr : ∀ e ∈ es, e.pc.toNat < n ∧ ∀ c ∈ e.cells, c < y.1.used.nextPowerOfTwo) (hc : ∀ c, esCnt es c < 2 ^ 32) (hl : es.length < 2 ^ 32) :
    runExec (Block := Block) y.1 y.2.1.steps n y.2.1.bytecodeCount (cntMax y.1 y.2.1 n) es =
      (let e := ProverAsm.Model.Segments.toExecution y
       let bcs := Array.ofFn (n := n) fun i ↦ y.2.1.bytecodeCount i.val
       ⟨e.mem, e.cycles, e.memUsed, e.unconstrainedReads.toList,
        ⟨(ProverAsm.Model.Trace.record es ⟨RowSet.new, Array.replicate n 0, Array.replicate e.mem.len 0⟩).rows.toTables, bcs,
          1 + max (bcs.foldl max 0) y.1.counts⟩⟩) := by
  have h1 := WalkMem.RunRecord.record_tables hr hc hl
  have h2 : (Array.range n).map y.2.1.bytecodeCount = Array.ofFn (n := n) fun i ↦ y.2.1.bytecodeCount i.val :=
    Array.ext (by simp) fun i h1 h2 ↦ by simp
  dsimp only [ProverAsm.Model.Segments.toExecution]
  rw [h1, ← cntMax_eq, ← h2]
  rfl

#guard_axioms runExec_published

end

end ProverX64V3Clmul.Execute.ExecOnce
