module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Heavy

/-!
# Allocation failures are stops

`atStop_of_atAllocFailure` and `SpecOrAlloc.orStop` (decision 22): the statement modules hold no theorem
(statement-scan), so they live here, verbatim, under their statement names.
-/

namespace ProverAsm.Statement

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- An allocation failure is at a stop entry. -/
theorem atStop_of_atAllocFailure [Kraken.Labels] {st : MachineState} (h : AtAllocFailure st) :
    AtStop st := by
  rcases h with ⟨l, hl, hpc⟩ | ⟨hpc, -⟩
  · refine ⟨l, ?_, hpc⟩
    simp only [allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [stopEntries]
  · exact ⟨_, by simp [stopEntries, handleErrorLabel], hpc⟩

/-- **A contract that stops only on an allocation failure may stop** (`SpecOrStop`). -/
theorem SpecOrAlloc.orStop [Host] {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrAlloc entry P Q) :
    ProverAsm.Runtime.SpecOrStop entry P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right atStop_of_atAllocFailure

end

#guard_axioms atStop_of_atAllocFailure
#guard_axioms SpecOrAlloc.orStop

end ProverAsm.Statement
