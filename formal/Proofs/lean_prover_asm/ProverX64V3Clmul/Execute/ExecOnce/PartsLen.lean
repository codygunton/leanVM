module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsStart
public import ProverX64V3Clmul.Execute.ExecOnce.Glue2
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Contract
import ProverAsm.Heavy

/-!
# The ids of `Plan::new`'s parts (x86-64)

Two facts of the model that the parts' marks need (`to_1216`):

- `eoPart_ids`: an id of a part is `noMark`, or below the number of the part's names;
- `eoPart_len`: the parts have as many ids as there are hints.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.Execute (RHint noMark listsPerTask)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (taskHints)

public section

variable {nc : Nat} {hs : List (Nat × List RHint)}

/-- **A part's ids name its names.** -/
theorem eoPart_ids (q : Nat) : ∀ s ∈ (eoPart nc hs q).2.1, s = noMark ∨ s < (eoPart nc hs q).1.length :=
  fun s h ↦ ((PlanJob.numberTask_inv (taskHints (eoLists nc hs) q)).vals s h).symm

/-- **The parts' ids are as many as the hints.** -/
theorem eoPart_len : ((List.range (eoTasks hs)).map fun q ↦ (eoPart nc hs q).2.1.length).sum =
    (hmFold nc hs hs.length).2.2 := by
  have e : (fun q ↦ (eoPart nc hs q).2.1.length) = fun q ↦ (taskHints (eoLists nc hs) q).length :=
    funext fun q ↦ (PlanJob.numberTask_inv (taskHints (eoLists nc hs) q)).ids
  have hl : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  have ht : eoTasks hs = ((eoLists nc hs).length + listsPerTask - 1) / listsPerTask := by
    rw [hl]
    unfold eoTasks listsPerTask
    omega
  rw [e, ht, tasks_sum, lists_count, hmFold_k (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]

end

#guard_axioms eoPart_ids
#guard_axioms eoPart_len

end ProverX64V3Clmul.Execute.ExecOnce
