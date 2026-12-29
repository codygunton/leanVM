module

public import ProverX64V3Clmul.Execute.SegRun.Worker.FactsDef

/-!
# Part of `RetainModel` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.RetainModel`:
`of_mem_fullList`, `mem_fullList`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun

public section

section
variable {K V : Type} {t : RawTable K V}

/-- A full bucket of a table is in its list of full buckets. -/
theorem mem_fullList {i : Nat} (hi : i ≤ t.mask) (hf : t.Full i) : i ∈ t.fullList := by
  simp only [RawTable.fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hf⟩

/-- A bucket in the list of full buckets is one, below the mask. -/
theorem of_mem_fullList {i : Nat} (h : i ∈ t.fullList) : i ≤ t.mask ∧ t.Full i := by
  simp only [RawTable.fullList, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨by omega, h.2⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
