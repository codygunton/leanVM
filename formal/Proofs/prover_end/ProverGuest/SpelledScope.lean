module

public import ProverGuest.Spelled
public import ProverGuest.PushesCount
import LeanVM.Guest.EndExecFinal
import ProverAsm.Heavy

/-!
# Areas can spell the aggregation guest's input, for each node in scope

**`spelled_scope`**: `spelled_guest` with no premise on the streams. The node's relation and limits give the execution (`GuestExecutionComplete`, proved in `lean_vm`), so the input is valid, and the counts of the streams (`streamsCount_guest`).
What is left is the program in memory (`ProgramOf`).

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM.Guest.Completeness (GuestChoice)

public section

/-- **Areas can spell the guest's input for each node in scope.** -/
theorem spelled_scope {c : GuestChoice} (hc : c.Valid) {p : ProverAsm.Model.Shim.Program} (hP : ProgramOf (guestInput c.statement c.witness c.ρ) p) : Spelled (guestInput c.statement c.witness c.ρ) :=
  let ⟨_, hex, _⟩ := LeanVM.Guest.EndExec.guestExecution_complete_holds c.statement c.witness hc.1 hc.2.1
  spelled_guest (validInput_guest hex) hP (streamsCount_guest hc.1 hc.2.1)

end

end ProverGuest

#guard_axioms ProverGuest.spelled_scope
