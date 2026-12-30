module

public import ProverX64V3Clmul.Shim.StartK.Frames

/-!
# The witness's blocks, as its drop frees them

`wBlocks_free`: the addresses of the witness `Vec`'s blocks (`wBlocks`, the order `drop` frees them
in) are the ones its drop glue frees (`witnessVecFree`); `wBlocks_reads`: what the drop reads lies
in them; `witnessVecOk_of`: the `Vec` and its elements' columns within their capacities.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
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


/-- **The witness `Vec` within its capacities**, from its length and its elements' shape. -/
theorem witnessVecOk_of {d : DataMem} {w : BitVec 64} (hlen : fieldOf d w 2 ≤ fieldOf d w 0)
    (hsh : WitnessShape d (fieldOf d w 1) (fieldOf d w 2)) : WitnessVecOk d w := by
  refine ⟨hlen, fun j hj ↦ ?_⟩
  unfold VecOk
  rw [fieldOf_24, fieldOf_24]
  exact hsh j hj

/-- **What the witness's drop reads lies in its blocks.** -/
theorem wBlocks_reads {d : DataMem} {w : BitVec 64} (hok : WitnessVecOk d w) :
    ∀ r ∈ witnessVecReads d w, ∃ b ∈ wBlocks d (fieldOf d w 1) (fieldOf d w 2) (fieldOf d w 0),
      Shim.Drop.Within r.1 r.2 b.1 b.2 := by
  intro r hr
  unfold witnessVecReads at hr
  rcases List.mem_append.mp hr with hr | hr
  · by_cases h0 : fieldOf d w 2 = 0
    · simp only [h0, ↓reduceIte] at hr; cases hr
    simp only [h0, ↓reduceIte, List.mem_singleton] at hr
    subst hr
    have hcap : fieldOf d w 0 ≠ 0 := fun h ↦ h0 (by have := hok.1; unfold VecOk at this; omega)
    refine ⟨(BitVec.ofNat 64 (fieldOf d w 1), 48 * fieldOf d w 0), ?_, ?_⟩
    · unfold wBlocks vecBlock
      simp only [hcap, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have := hok.1
      unfold VecOk at this
      unfold Shim.Drop.Within ptrOf
      exact ⟨Nat.le_refl _, by simp only; omega⟩
  · obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
    have hj := List.mem_range.mp hj
    have hcol := hok.2 j hj
    let e := BitVec.ofNat 64 (fieldOf d w 1) + BitVec.ofNat 64 (48 * j)
    have he : ptrOf d w 1 + BitVec.ofNat 64 (48 * j) = e := rfl
    rw [he] at hr hcol
    unfold vecVecReads at hr
    unfold VecOk at hcol
    have hcol' : fieldOf d e 5 ≤ fieldOf d e 3 := by rw [fieldOf_24, fieldOf_24] at hcol; exact hcol
    by_cases h0 : fieldOf d (e + 24#64) 2 = 0
    · simp only [h0, ↓reduceIte] at hr; cases hr
    simp only [h0, ↓reduceIte, List.mem_singleton] at hr
    subst hr
    have h0' : fieldOf d e 5 ≠ 0 := by rw [fieldOf_24] at h0; exact h0
    have hcap : fieldOf d e 3 ≠ 0 := fun h ↦ h0' (by omega)
    refine ⟨(BitVec.ofNat 64 (fieldOf d e 4), 24 * fieldOf d e 3), ?_, ?_⟩
    · unfold wBlocks elemsBlocks
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩,
        (?_ : (BitVec.ofNat 64 (fieldOf d e 4), 24 * fieldOf d e 3) ∈ elemBlocks d e)⟩)
      unfold elemBlocks vecBlock
      simp only [hcap, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · have hq : ptrOf d (e + 24#64) 1 = BitVec.ofNat 64 (fieldOf d e 4) := by
        unfold ptrOf; rw [fieldOf_24]
      have hl : fieldOf d (e + 24#64) 2 = fieldOf d e 5 := fieldOf_24 d e 2
      show Shim.Drop.Within (ptrOf d (e + 24#64) 1) (24 * fieldOf d (e + 24#64) 2) _ _
      rw [hq, hl]
      exact ⟨Nat.le_refl _, by simp only; omega⟩

/-- A `Vec`'s buffer, as its drop frees it, in memory that agrees on its first two words. -/
theorem vecFree_congr {d d' : DataMem} {a : BitVec 64} (h : AgreeAt d d' a 16) :
    vecFree d' a = vecFree d a := by
  unfold vecFree ptrOf
  rw [h.field (k := 0) (by omega), h.field (k := 1) (by omega)]

/-- A `Vec<Vec<T>>`'s buffers and reads in memory that agrees on its 24 bytes and on its reads. -/
theorem vecVecFree_congr {d d' : DataMem} {a : BitVec 64} (h : AgreeAt d d' a 24)
    (hr : ∀ r ∈ vecVecReads d a, AgreeAt d d' r.1 r.2) :
    vecVecFree d' a = vecVecFree d a ∧ vecVecReads d' a = vecVecReads d a := by
  have h1 := h.field (k := 1) (by omega)
  have h2 := h.field (k := 2) (by omega)
  have hp : ptrOf d' a 1 = ptrOf d a 1 := by unfold ptrOf; rw [h1]
  refine ⟨?_, by unfold vecVecReads; rw [hp, h2]⟩
  unfold vecVecFree arrayFree
  rw [vecFree_congr (h.mono (by omega)), hp, h2]
  refine congrArg (· ++ vecFree d a) (flatMap_congr' fun i hi ↦ vecFree_congr ?_)
  have hi := List.mem_range.mp hi
  have hq := hr (ptrOf d a 1, 24 * fieldOf d a 2) (by
    unfold vecVecReads; simp only [show fieldOf d a 2 ≠ 0 by omega, ↓reduceIte]
    exact List.mem_singleton_self _)
  exact (hq.shift (o := 24 * i) (m := 24) (by omega)).mono (by omega)

/-- **The witness's drop's view of it** in memory that agrees on its 24 bytes and its reads. -/
theorem witness_congr {d d' : DataMem} {a : BitVec 64} (ha : AgreeAt d d' a 24)
    (hr : ∀ r ∈ witnessVecReads d a, AgreeAt d d' r.1 r.2) (hok : WitnessVecOk d a) :
    witnessVecFree d' a = witnessVecFree d a ∧ witnessVecReads d' a = witnessVecReads d a ∧
      WitnessVecOk d' a := by
  have h0 := ha.field (k := 0) (by omega)
  have h1 := ha.field (k := 1) (by omega)
  have h2 := ha.field (k := 2) (by omega)
  have hp : ptrOf d' a 1 = ptrOf d a 1 := by unfold ptrOf; rw [h1]
  have hel : ∀ j < fieldOf d a 2, AgreeAt d d' (ptrOf d a 1 + BitVec.ofNat 64 (48 * j)) 48 := by
    intro j hj
    have hq := hr (ptrOf d a 1, 48 * fieldOf d a 2) (by
      unfold witnessVecReads; simp only [show fieldOf d a 2 ≠ 0 by omega, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_singleton_self _))
    exact hq.shift (by omega)
  have he24 : ∀ j < fieldOf d a 2,
      AgreeAt d d' (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64) 24 := fun j hj ↦ by
    have := (hel j hj).shift (o := 24) (m := 24) (by omega)
    rwa [show BitVec.ofNat 64 24 = 24#64 from rfl] at this
  have hvv : ∀ j < fieldOf d a 2,
      vecVecFree d' (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64) =
        vecVecFree d (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64) ∧
      vecVecReads d' (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64) =
        vecVecReads d (ptrOf d a 1 + BitVec.ofNat 64 (48 * j) + 24#64) := fun j hj ↦
    vecVecFree_congr (he24 j hj) fun r hr' ↦ hr r (by
      unfold witnessVecReads
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hr'⟩))
  refine ⟨?_, ?_, ?_⟩
  · unfold witnessVecFree arrayFree
    rw [hp, h2, vecFree_congr (ha.mono (by omega))]
    refine congrArg (· ++ vecFree d a) (flatMap_congr' fun j hj ↦ ?_)
    have hj := List.mem_range.mp hj
    unfold elemFree
    rw [vecFree_congr ((hel j hj).mono (by omega)), (hvv j hj).1]
  · unfold witnessVecReads
    rw [hp, h2]
    exact congrArg₂ (· ++ ·) rfl (flatMap_congr' fun j hj ↦ (hvv j (List.mem_range.mp hj)).2)
  · obtain ⟨hv, hcols⟩ := hok
    refine ⟨by unfold VecOk; rw [h0, h2]; exact hv, fun j hj ↦ ?_⟩
    rw [h2] at hj
    rw [hp]
    have := hcols j hj
    unfold VecOk at this ⊢
    rw [(he24 j hj).field (k := 2) (by omega), (he24 j hj).field (k := 0) (by omega)]
    exact this

end

end ProverX64V3Clmul.Shim.StartK
