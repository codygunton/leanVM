module

public import ProverAsm.Model.ExecOrch.Segments
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.Shim.Decode
public import ProverAsm.Model.Segments.GPowTable

/-!
# The executor's run as `execute_with` returns it (`ExecRel`)

`execute::execute_with` runs the program with parallel segments (`cpu/segments.rs`) and reruns it
serially when a segment's check fails. The model has that run as a relation
(`Segments.ExecuteAsSeg`: the segments' tiling, the dispatch, the merge), not as a function, so a
contract cannot name *the* run: it names *a* run the model allows (`ExecRel`), and what follows for
the statement's execution is `ExecOrch`'s (`executeAsSeg_simE`, `prove_outcome_seg`: the memory's
length and words, the step count, and on an error its `pc` and its fault's code).

* `planOf`: the plan `Plan::new` builds from the shim's program (`execute.rs:842`), its hint map in
  the order the program in memory iterates it.
* `ExecRel`: `run` is what `execute_as` with segments returns (`ExecuteAsSeg`, `GPow` the g-power
  table, `threads` the pool's threads): its error, or its execution with *some* trace and the lanes
  its `KECCAK` steps read (`ExecOrch.ExecutesAs`'s shape, `run` in place of the callee).
  **Gap kept open**: the model's execution has no trace, so the trace is existential here; that the
  segmented run's trace is the serial run's is the open model theorem of the segments' rows
  (SegRowsModel), not assumed.
* `withRun`: the callees with `execute_with` returning `run`, as `cpu::prove`'s contract names
  the run it made.
* `segExecutesAs_of`: callees whose `execute_with` returns, on the program, a run `ExecRel` allows
  meet `ExecOrch.SegExecutesAs` there, so `ExecOrch`'s and `End`'s theorems on a run with segments
  (`prove_outcome_seg`, `proveBytes_spec`) apply.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Model.ExecOrch

@[expose] public section

/-- The plan `Plan::new` builds from the program and its witness (`execute_once`, `execute.rs:842`),
its hint map in the order the program in memory iterates it. -/
def planOf (program : ProverAsm.Model.Shim.Program) : ProverAsm.Model.Execute.Plan :=
  (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints)
    program.decoded.witness).1

variable {Program Trace Block KeccakWitness : Type}

/-- **A run `execute_with` may return** on the plan `plan`, the witness streams `hints` and the
public input `input`, with `threads` threads: `execute_as` with segments returns `res`
(`Segments.ExecuteAsSeg`), and `run` is its error, or its execution with some trace (the gap: see
the module's doc) and the lanes its `KECCAK` steps read. -/
def ExecRel (threads : Nat) (plan : ProverAsm.Model.Execute.Plan)
    (hints : List (String × List (List E))) (input : E × E)
    (run : Except ProverAsm.Model.Execute.ExecError
      (ProverAsm.Model.Orch.Execution (ExecTypes Program Trace Block KeccakWitness)) × Blocks) : Prop :=
  ∃ res, ProverAsm.Model.Segments.ExecuteAsSeg ProverAsm.Model.Hints.GPow plan
      (ProverAsm.Model.Segments.segMachine plan) threads hints input res ∧
    match res with
    | .ok r => ∃ tr, run = (.ok (toOrch r tr), blocksOf r)
    | .error e => run.1 = .error e

/-- The callees `C` with `execute_with` returning `run`. -/
def withRun (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    (run : Except ProverAsm.Model.Execute.ExecError
      (ProverAsm.Model.Orch.Execution (ExecTypes Program Trace Block KeccakWitness)) × Blocks) :
    Callees (ExecTypes Program Trace Block KeccakWitness) :=
  { C with executeWith := fun _ _ _ ↦ run }

/-- **A run `execute_with` may return is the run with segments**: callees whose `execute_with`
returns such a run on the program meet `SegExecutesAs` there. -/
theorem segExecutesAs_of {threads : Nat} {plan : ProverAsm.Model.Execute.Plan}
    {hints : List (String × List (List E))} {input : E × E}
    {C : Callees (ExecTypes Program Trace Block KeccakWitness)} {program : Program}
    (h : ExecRel threads plan hints input (C.executeWith program hints input)) :
    SegExecutesAs C ProverAsm.Model.Hints.GPow plan threads program hints input := by
  obtain ⟨res, hres, hrun⟩ := h
  refine ⟨res, hres, ?_⟩
  cases res with
  | ok r => exact hrun
  | error e => exact hrun

end

end ProverAsm.Contract.Prove
