module

public import Spec.Data.AdviceHints
public import ProverAsm.Model.Segments.EventsFit
import all Spec.Data.AdviceHints
import ProverAsm.Heavy

/-!
# The aggregation guest has `eventsFit`

**`eventsFit_guest`**: an advice with the guest's hint table (`Spec.Data.AdviceHints`, which `guest-export` writes from the Rust compiler) has `eventsFit`, with any `main` frame and any witness streams. So each call on the guest has it, also one for a node with an
invalid child: the pushes do not enter, and nothing of the run does. The kernel evaluates the table function by function.

`guest_reads_le`: the hints of one pc look at `2 ^ 10` cells at most, far below the limit of `eventsFit`, `2 ^ 30 - 8`.

**Not said**: that a caller passes this table.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverAsm.Model.Segments

open LeanVM.Prover LeanVM.Guest

private theorem fns_reads : Data.adviceFns.all (fun f ↦ f.2.2.all fun e ↦ decide ((e.2.map hintReads).sum ≤ 2 ^ 10)) = true := by decide +kernel

public section

/-- **The guest's hints of one pc look at few cells.** -/
theorem guest_reads_le : ∀ e ∈ Data.adviceHints, (e.2.map hintReads).sum ≤ 2 ^ 10 := fun e he ↦ by
  rw [Data.adviceHints, List.mem_flatten] at he
  obtain ⟨l, hl, he⟩ := he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fns_reads f hf) e he)

/-- **An advice with the guest's hints has `eventsFit`.** -/
theorem eventsFit_guest {adv : Exec.Advice} (h : adv.hints = Data.adviceHints) : eventsFit adv = true := by
  rw [eventsFit, h]
  exact List.all_eq_true.mpr fun e he ↦ decide_eq_true (Nat.le_trans (guest_reads_le e he) (by decide))

end

#guard_axioms guest_reads_le
#guard_axioms eventsFit_guest

end ProverAsm.Model.Segments
