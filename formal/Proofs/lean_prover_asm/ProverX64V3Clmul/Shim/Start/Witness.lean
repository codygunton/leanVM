module

public import ProverX64V3Clmul.Shim.Start.Frames

/-!
# The witness's blocks, as its drop frees them

`wBlocks_free`: the addresses of the witness `Vec`'s blocks (`wBlocks`, the order `drop` frees them
in) are the ones its drop glue frees (`witnessVecFree`); `wBlocks_reads`: what the drop reads lies
in them; `witnessVecOk_of`: the `Vec` and its elements' columns within their capacities.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree vecVecFree vecVecReads VecOk)

@[expose] public section

theorem fieldOf_add (d : DataMem) (b : BitVec 64) (j k : Nat) :
    fieldOf d (b + BitVec.ofNat 64 (8 * j)) k = fieldOf d b (j + k) := by
  unfold fieldOf
  rw [addr2, show 8 * j + 8 * k = 8 * (j + k) by omega]

theorem fieldOf_24 (d : DataMem) (b : BitVec 64) (k : Nat) :
    fieldOf d (b + 24#64) k = fieldOf d b (3 + k) := fieldOf_add d b 3 k

/-- A `Vec`'s block's address, as its drop frees it. -/
theorem vecBlock_fst (size : Nat) (d : DataMem) (a : BitVec 64) :
    (vecBlock size (fieldOf d a 0) (fieldOf d a 1)).map (·.1) = vecFree d a := by
  unfold vecBlock vecFree ptrOf
  split <;> rfl

/-- The columns' buffers, as their drop frees them. -/
theorem innerBlocks_fst (d : DataMem) (v : BitVec 64) (n : Nat) :
    (innerBlocks d v 0 n).map (·.1) = arrayFree 24 v n (vecFree d) := by
  unfold innerBlocks arrayFree
  rw [List.map_flatMap, List.range_eq_range']
  exact flatMap_congr' fun j _ ↦ vecBlock_fst 24 d _

/-- An element's blocks, as its drop frees them. -/
theorem elemBlocks_fst (d : DataMem) (e : BitVec 64) :
    (elemBlocks d e).map (·.1) = elemFree d e := by
  unfold elemBlocks elemFree vecVecFree
  simp only [List.map_append]
  rw [vecBlock_fst, innerBlocks_fst]
  have h1 : ptrOf d (e + 24#64) 1 = BitVec.ofNat 64 (fieldOf d e 4) := by
    unfold ptrOf; rw [fieldOf_24]
  have h2 : fieldOf d (e + 24#64) 2 = fieldOf d e 5 := fieldOf_24 d e 2
  have h3 : vecFree d (e + 24#64) = (vecBlock 24 (fieldOf d e 3) (fieldOf d e 4)).map (·.1) := by
    rw [show fieldOf d e 3 = fieldOf d (e + 24#64) 0 from (fieldOf_24 d e 0).symm,
      show fieldOf d e 4 = fieldOf d (e + 24#64) 1 from (fieldOf_24 d e 1).symm, vecBlock_fst]
  rw [h1, h2, h3, List.append_assoc]

/-- **The witness's blocks are what its drop frees**, the `Vec`'s words at `w`. -/
theorem wBlocks_free (d : DataMem) (w : BitVec 64) :
    (wBlocks d (fieldOf d w 1) (fieldOf d w 2) (fieldOf d w 0)).map (·.1) =
      witnessVecFree d w := by
  have h1 : (elemsBlocks d (BitVec.ofNat 64 (fieldOf d w 1)) 0 (fieldOf d w 2)).map (·.1) =
      arrayFree 48 (ptrOf d w 1) (fieldOf d w 2) (elemFree d) := by
    unfold elemsBlocks arrayFree ptrOf
    rw [List.map_flatMap, List.range_eq_range']
    exact flatMap_congr' fun j _ ↦ elemBlocks_fst d _
  unfold wBlocks witnessVecFree
  rw [List.map_append, h1, vecBlock_fst]

end

end ProverX64V3Clmul.Shim.Start
