module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Facts

/-!
# The segment worker: `retain`'s model

The facts about the seeds' table and the own cells that the `retain` loops' steps and the
`Prediction::own` call use:

- `items_eq`: a table's `items` is its count of full buckets (`Rep`);
- `retainTo_full`: `retain` after every full bucket is `RawTable.retain`;
- `retain_nil`: `retain` leaves a table with no full bucket unchanged;
- `F1_eq`: the own cells after a full pass are the segment's start's (`segInit`'s), the seeds'
  keys distinct.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Model.Execute (Mem Cell WalkState GPowTable)

open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable predArgs foldHash low segInit
  segMachine)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Execute.SegRun

public section

/-! ## The table -/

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
