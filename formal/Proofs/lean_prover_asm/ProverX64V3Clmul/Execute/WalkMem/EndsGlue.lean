module

public import ProverX64V3Clmul.DropGlue.Contract

/-!
# `drop_glue::<RowSet>` on the empty `RowSet`

The write-back (`.LBB484_1081`) drops the `RowSet` placeholder it took out of the `Run`
(`DropGlue.RowSetDropSpec`): six empty `Rows`, which own no block (`rowSet_empty`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Glue

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.DropGlue

/-- **A `RowSet` of six empty `Rows`** (each's capacity and length `0`) owns no block: its drop
frees nothing, reads nothing in a block, and each `Rows` is within its capacity. -/
public theorem rowSet_empty {d : DataMem} {a : BitVec 64}
    (hz : ∀ j < 6, fieldOf d (a + BitVec.ofNat 64 (32 * j)) 0 = 0 ∧
      fieldOf d (a + BitVec.ofNat 64 (32 * j)) 2 = 0) :
    rowSetFree d a = [] ∧ rowSetReads d a = [] ∧ RowSetOk d a := by
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · unfold rowSetFree fieldsFree arrayFree
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨h0, h2⟩ := hz j (List.mem_range.mp hj)
    simp [rowsFree, vecVecFree, arrayFree, vecFree, h0, h2]
  · unfold rowSetReads fieldsReads
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨-, h2⟩ := hz j (List.mem_range.mp hj)
    simp [vecVecReads, h2]
  · obtain ⟨h0, h2⟩ := hz j hj
    unfold VecOk
    omega

end ProverX64V3Clmul.Execute.WalkMem.Glue
