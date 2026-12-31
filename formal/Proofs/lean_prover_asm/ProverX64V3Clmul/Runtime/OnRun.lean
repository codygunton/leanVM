module

public import ProverX64V3Clmul.Runtime.OnPath

/-!
# States before an end, on the theorem's list

An end `E st` may say that the run came to `st` through other states: a call, its return with an error. As a fact of `st` alone it says so of some run to `st`. `exists_listed` says more.

**On one list with the end.** `OnPath a C st` is a chain of runs from `a` through the states `C` to `st`, and `OnPath.steps` gives a list of all states of a run that has `C` in this order.
- **`exists_listed`**: a theorem has a list of all states of a run, with an end in `E` on it. If each end in `E` has such a chain `C` before it, there is a list with `C` and the end in order. The list is a path of the machine to the same state, as in the theorem.

**For any set `On` of states.** `eventually_on`: a call from a state in `On` comes back to a state in `On`, reached from the first; or to one that is not in `On`. So a walk can record the call and its return as states of `On`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64
open scoped List

public section

variable [Host] {P On : MachineState → Prop} {a st : MachineState}

/-- **An end with a chain before it, on one list with all states of the run.** `hE`: each end in `E` has a chain `C` from `a`, and `D L q` holds of each list `L` that has `C` in order. -/
theorem exists_listed {P : List MachineState → Prop} {E : MachineState → Prop} {D : List MachineState → MachineState → Prop} (hE : ∀ q, E q → ∃ C, OnPath a C q ∧ ∀ L, C <+ L → D L q)
    (h : ∃ l, Steps a l st ∧ (P (a :: l) ∨ ∃ q ∈ a :: l, E q)) : ∃ l, Steps a l st ∧ (P (a :: l) ∨ ∃ q, D (a :: l) q) := by
  obtain ⟨l, h1, h | ⟨q, hq, h⟩⟩ := h
  · exact ⟨l, h1, .inl h⟩
  · obtain ⟨C, h2, h3⟩ := hE q h
    obtain ⟨l1, h4, h5⟩ := h2.steps
    obtain ⟨l2, h6⟩ := runs_steps (h1.onPath.mem hq).2
    exact ⟨l1 ++ (l2 ++ [st]), h4.append h6, .inr ⟨q, h3 _ (.cons _ (h5.trans (List.sublist_append_left _ _)))⟩⟩

/-- **A run from `st` ends in a state of `On` that is reached from `st`, itself in `On`**; or in one that is not in `On`. -/
theorem eventually_on (h : Eventually (step1 Host.exe) P st) : Eventually (step1 Host.exe) (fun st' ↦ (P st' ∧ On st ∧ On st' ∧ Runs Host.exe st st') ∨ ¬ On st') st := by
  by_cases hr : On st
  · exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st' h ↦ (Classical.em (On st')).imp (fun h' ↦ ⟨h.1, hr, h', h.2⟩) id
  · exact .done _ (.inr hr)

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.exists_listed
#guard_axioms ProverX64V3Clmul.DispKit.eventually_on
