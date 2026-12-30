module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Model.Trace.Tables
public import ProverAsm.Model.Witness.Columns.Values
public import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Model.Witness.Columns.Witness
import ProverAsm.Model.End.Count
import ProverAsm.Model.Execute.GInj
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# What the executor owes for the build's conditions

`RunRows` states, in the terms of the executor's model, that the run's data agree with the specification's rows: the
program's instructions, the recorded trace (`RowSet.Records`, `record_entries`'s conclusion), the memory with its
counts and the steps' lanes. `rowCounts`: the number of rows of each table.

**Open.** `RunRows` itself: nothing says yet that the bytes of an executed run are `BuildArgs` that satisfy it.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout
open ProverAsm.Model.Trace (insAt)
open ProverAsm.Model.Witness.Columns (RunAgrees)
open ProverAsm.Model.Witness.Tables (entriesOf)

@[expose] public section

/-- **The build's arguments are those of a run**: on the program `prog`, with the memory `img` of `2^κ` cells and the
steps `steps`.

- `code`, `size`: `isa::Program`'s instructions are the program's;
- `trace`: the recorded rows record the steps' entries;
- `agrees`: the memory, the counts and the lanes of the `KECCAK` steps are those of the rows;
- the four bounds: a valid input's (`ReplayFacts`, `HoldsPublicInput`). -/
structure RunRows (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) :
    Prop where
  logSize : prog.logSize < 30
  memGe : minLogMem ≤ κ
  memLe : κ ≤ maxLogMem
  stepsLe : steps.size ≤ 2 ^ 30
  size : a.prog.size = 2 ^ prog.logSize
  code : ∀ n < 2 ^ prog.logSize, (a.prog.getD n default).toIns = insAt prog n
  trace : ∃ rs : ProverAsm.Model.Trace.RowSet, a.trace = rs.toTables ∧
    rs.Records (powIndex κ) img prog a.prog (entriesOf (powIndex κ) img prog.logSize steps).tabs
  agrees : RunAgrees img (rowsOf (powIndex κ) img prog.logSize steps) a.run

section
variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- The six row counts. -/
def rowCounts (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) : Vector Nat 6 :=
  Vector.ofFn fun t => ((rowsOf (powIndex κ) img prog.logSize steps).tabs.getD t.val #[]).size

end

end

end ProverAsm.Contract.Prove
