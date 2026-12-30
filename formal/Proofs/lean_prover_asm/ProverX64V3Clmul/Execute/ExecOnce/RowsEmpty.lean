module

public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows

/-!
# The empty `RowSet` is aligned (x86-64)

`Run::new` makes six `Vec::new()`: capacity `0`, the dangling pointer `8`, no chunk. `rhAligned_empty`: a `RowSet` that lies as these six is aligned,
whatever headers one reads it with. So `segments::run`'s precondition has its clause `rowsAligned` at `execute_once`'s call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt)

public section

/-- **A `RowSet` of six empty tables is aligned.** -/
theorem rhAligned_empty {d : DataMem} {a : BitVec 64} (h : RowSetAt d a (List.replicate 6 ⟨⟨0, 8⟩, []⟩)) {rh : List RowsHdr} (hr : RowSetAt d a rh) :
    SegRun.RhAligned rh := by
  intro r hr'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
  have hj6 : j < 6 := hr.1 ▸ hj
  obtain ⟨n, ⟨-, p1, l1, -⟩, -⟩ := h.2 j (by rw [List.length_replicate]; exact hj6)
  obtain ⟨n', ⟨-, p2, l2, -⟩, -⟩ := hr.2 j hj
  rw [List.getElem_replicate] at p1 l1
  have ep : rh[j].outer.ptr = 8 := BitVec.eq_of_toNat_eq (p2.2.symm.trans p1.2)
  have el : rh[j].chunks = [] := List.eq_nil_of_length_eq_zero (l2.2.symm.trans l1.2)
  rw [ep, el]
  exact ⟨⟨by decide, by decide⟩, fun _ hv ↦ absurd hv List.not_mem_nil⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.rhAligned_empty
