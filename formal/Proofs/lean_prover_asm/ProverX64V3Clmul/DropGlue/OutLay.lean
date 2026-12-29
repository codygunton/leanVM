module

public import ProverX64V3Clmul.DropGlue.Obj
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment

/-!
# The drops in `execute`'s tail: contracts and layouts (x86-64)

The contracts, each with the hole left alone (`GlueSpecH`), of `drop_glue::<Segment>`
(`SegmentDropSpecH`), `drop_glue::<GPow>` (`GPowDropSpecH`) and the drop of a segment worker's output,
`(Run, Segment, Vec<[u64; 25]>)` (`RunVec2DropSpecH`), and what a caller needs of a layout (`Obj.Lay`:
the addresses and the reads from memory that agrees): `segLay`, `rowSetLay`, `runVec2Lay`. The proofs of
the contracts are in `GPow`, `Segment` and `RunVec2`.
-/

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.DropGlue.Obj

/-! ## `GPow` -/

namespace ProverX64V3Clmul.DropGlue.GPow

@[expose] public section

/-- `GPow`'s five `Vec`s' buffers, in the order its drop frees them. -/
def gpowFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  vecFree d (a + BitVec.ofNat 64 0) ++ vecFree d (a + BitVec.ofNat 64 24) ++ vecFree d (a + BitVec.ofNat 64 48) ++
    vecFree d (a + BitVec.ofNat 64 80) ++ vecFree d (a + BitVec.ofNat 64 104)

/-- **`drop_glue::<GPow>`'s contract**, the hole left alone. -/
def GPowDropSpecH [Host] := GlueSpecH ProverX64V3Clmul.Execute.HintsGPowGPow.entryLabel 120 (fun _ _ ↦ True) gpowFree fun _ _ ↦ []

end

end ProverX64V3Clmul.DropGlue.GPow

/-! ## `Segment` -/

namespace ProverX64V3Clmul.DropGlue.Seg

@[expose] public section

/-- **`drop_glue::<Segment>`'s contract**, the hole left alone. -/
def SegmentDropSpecH [Host] := GlueSpecH ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel 208 SegOk segFree segReads

end

public section

/-- A table's bytes `o` past its start, from memory that agrees on it. -/
theorem agree_at {d d' : DataMem} {a b : BitVec 64} {n o m : Nat} (h : AgreeOn d d' a n) (hm : o + m ≤ n)
    (e : a + BitVec.ofNat 64 o = b) : AgreeOn d d' b m := e ▸ h.sub hm

/-- **The links from memory that agrees** on their map and their table's block. -/
theorem links_congr {d d' : DataMem} {h : BitVec 64} (hh : AgreeOn d d' h 32)
    (hr : ∀ r ∈ linksReads d h, AgreeOn d d' r.1 r.2) :
    linksFree d' h = linksFree d h ∧ linksReads d' h = linksReads d h ∧ (LinksOk d h → LinksOk d' h) := by
  have f0 := hh.field (k := 0) (by decide)
  have f1 := hh.field (k := 1) (by decide)
  have f3 := hh.field (k := 3) (by decide)
  have hp : ptrOf d' h 0 = ptrOf d h 0 := by simp only [ptrOf, f0]
  by_cases h0 : fieldOf d h 1 = 0
  · refine ⟨?_, ?_, fun _ hne ↦ absurd (f1.trans h0) hne⟩
    · simp only [linksFree, f1, h0, ↓reduceIte]
    · simp only [linksReads, f1, h0, ↓reduceIte]
  have hT : AgreeOn d d' (ptrOf d h 0 - BitVec.ofNat 64 (32 * (fieldOf d h 1 + 1)))
      (33 * (fieldOf d h 1 + 1) + 16) :=
    hr (ptrOf d h 0 - BitVec.ofNat 64 (32 * (fieldOf d h 1 + 1)), 33 * (fieldOf d h 1 + 1) + 16)
      (by simp only [linksReads, h0, ↓reduceIte, List.mem_singleton])
  have hC : AgreeOn d d' (ptrOf d h 0) (fieldOf d h 1 + 1 + 16) :=
    agree_at hT (o := 32 * (fieldOf d h 1 + 1)) (by omega) (BitVec.sub_add_cancel _ _)
  have hfull : (List.range (fieldOf d h 1 + 1)).filter (full d' (ptrOf d h 0)) =
      (List.range (fieldOf d h 1 + 1)).filter (full d (ptrOf d h 0)) :=
    List.filter_congr fun i hi ↦ by
      have hi := List.mem_range.mp hi
      simp only [full, bucketFull, hC i (by omega)]
  have hv : ∀ i ∈ (List.range (fieldOf d h 1 + 1)).filter (full d (ptrOf d h 0)),
      vecFree d' (ptrOf d h 0 - BitVec.ofNat 64 (32 * (i + 1)) + 8#64) =
        vecFree d (ptrOf d h 0 - BitVec.ofNat 64 (32 * (i + 1)) + 8#64) := fun i hi ↦ by
    have hi := List.mem_range.mp (List.mem_filter.mp hi).1
    refine AgreeOn.vec (n := 16) (agree_at hT (o := 32 * (fieldOf d h 1 - i) + 8) (by omega) ?_) (Nat.le_refl _)
    rw [show 32 * (fieldOf d h 1 + 1) = 32 * (fieldOf d h 1 - i) + 32 * (i + 1) by omega, BitVec.ofNat_add,
      BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl]
    generalize BitVec.ofNat 64 (32 * (fieldOf d h 1 - i)) = x
    generalize BitVec.ofNat 64 (32 * (i + 1)) = y
    bv_omega
  refine ⟨?_, ?_, fun hok _ ↦ ?_⟩
  · simp only [linksFree, f1, hp, h0, ↓reduceIte, hfull, flatMap_congr hv]
  · simp only [linksReads, f1, hp]
  · rw [f0, f1, f3, hp, hfull]
    exact hok h0

/-- **The segment's layout**, for a drop that calls its drop. -/
theorem segLay : Lay 208 SegOk segFree segReads where
  congr := fun {d d' c} ho hr ↦ by
    obtain ⟨h1, h2, h3⟩ := links_congr (d := d) (d' := d') (h := c + 152#64) (ho.sub (o := 152) (by decide)) hr
    have f : ∀ j < 26, fieldOf d' c j = fieldOf d c j := fun j hj ↦ ho.field (by omega)
    have p : ∀ j < 26, ptrOf d' c j = ptrOf d c j := fun j hj ↦ by simp only [ptrOf, f j hj]
    refine ⟨?_, h2, fun ⟨a1, a2, a3, a4⟩ ↦ ⟨?_, ?_, h3 a3, ?_⟩⟩
    · simp only [segFree, f 12 (by decide), f 16 (by decide), f 25 (by decide), p 11 (by decide), p 15 (by decide),
        p 24 (by decide), h1, ho.vec (by decide), (ho.sub (o := 24) (m := 24) (by decide)).vec (by decide),
        (ho.sub (o := 48) (m := 24) (by decide)).vec (by decide)]
    · rw [f 12 (by decide)]; exact a1
    · rw [f 16 (by decide)]; exact a2
    · rw [f 25 (by decide)]; exact a4
  mem := fun {d c} _ r hr ↦ by
    by_cases h0 : fieldOf d (c + 152#64) 1 = 0
    · simp only [segReads, linksReads, h0, ↓reduceIte, List.not_mem_nil] at hr
    · simp only [segReads, linksReads, h0, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      refine ⟨by dsimp only; omega, ?_⟩
      have : ptrOf d (c + 152#64) 0 - BitVec.ofNat 64 (32 * (fieldOf d (c + 152#64) 1 + 1)) ∈
          linksFree d (c + 152#64) := by
        simp only [linksFree, h0, ↓reduceIte, tableFree,
          show (32 * (fieldOf d (c + 152#64) 1 + 1) + 15) / 16 * 16 = 32 * (fieldOf d (c + 152#64) 1 + 1) by omega]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      simp only [segFree, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr this))))

end

end ProverX64V3Clmul.DropGlue.Seg

/-! ## A segment worker's output -/

namespace ProverX64V3Clmul.DropGlue.RunVec2

open ProverX64V3Clmul.DropGlue.RowSet (vecFree_ne)

@[expose] public section

/-- The output's addresses, in the order its drop frees them. -/
def runVec2Free (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  vecFree d (a + BitVec.ofNat 64 0) ++ vecFree d (a + BitVec.ofNat 64 24) ++
    rowSetFree d (a + BitVec.ofNat 64 48) ++ optVecFree d (a + BitVec.ofNat 64 240) ++
    segFree d (a + BitVec.ofNat 64 288) ++ vecFree d (a + BitVec.ofNat 64 560)

/-- What the drop reads in the output's blocks. -/
def runVec2Reads (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  rowSetReads d (a + BitVec.ofNat 64 48) ++ segReads d (a + BitVec.ofNat 64 288)

/-- The `RowSet`'s rows within their capacities, the segment's tables well formed. -/
def RunVec2Ok (d : DataMem) (a : BitVec 64) : Prop :=
  RowSetOk d (a + BitVec.ofNat 64 48) ∧ SegOk d (a + BitVec.ofNat 64 288)

/-- **The output's drop's contract**, the hole left alone. -/
def RunVec2DropSpecH [Host] := GlueSpecH ProverX64V3Clmul.Execute.ExecuteRunVec2.entryLabel 584 RunVec2Ok runVec2Free runVec2Reads

end

public section

/-- A `Vec<Vec<T>>`'s addresses and reads from memory that agrees on its 24 bytes and on what its drop
reads. -/
theorem vecVec_congr {d d' : DataMem} {a : BitVec 64} (ho : AgreeOn d d' a 24)
    (hr : ∀ r ∈ vecVecReads d a, AgreeOn d d' r.1 r.2) :
    vecVecFree d' a = vecVecFree d a ∧ vecVecReads d' a = vecVecReads d a ∧ (VecOk d a → VecOk d' a) := by
  have f0 := ho.field (k := 0) (by decide)
  have f1 := ho.field (k := 1) (by decide)
  have f2 := ho.field (k := 2) (by decide)
  have hp : ptrOf d' a 1 = ptrOf d a 1 := by simp only [ptrOf, f1]
  have hel : ∀ i ∈ List.range (fieldOf d a 2), vecFree d' (ptrOf d a 1 + BitVec.ofNat 64 (24 * i)) =
      vecFree d (ptrOf d a 1 + BitVec.ofNat 64 (24 * i)) := by
    intro i hi
    have hi := List.mem_range.mp hi
    have hR : AgreeOn d d' (ptrOf d a 1) (24 * fieldOf d a 2) := hr (ptrOf d a 1, 24 * fieldOf d a 2) (by
      simp only [vecVecReads, show fieldOf d a 2 ≠ 0 by omega, ↓reduceIte, List.mem_singleton])
    exact (hR.sub (o := 24 * i) (m := 24) (by omega)).vec (by decide)
  refine ⟨?_, by simp only [vecVecReads, f2, hp], by simp only [VecOk, f0, f2, imp_self]⟩
  simp only [vecVecFree, arrayFree, hp, f2, ho.vec (show 16 ≤ 24 by decide), flatMap_congr hel]

/-- **The `RowSet`'s layout**, for a drop that calls its drop. -/
theorem rowSetLay : Lay 184 RowSetOk rowSetFree rowSetReads where
  congr := fun {d d' c} ho hr ↦ by
    have hj : ∀ j ∈ List.range 6, vecVecFree d' (c + BitVec.ofNat 64 (32 * j)) =
          vecVecFree d (c + BitVec.ofNat 64 (32 * j)) ∧
        vecVecReads d' (c + BitVec.ofNat 64 (32 * j)) = vecVecReads d (c + BitVec.ofNat 64 (32 * j)) ∧
        (VecOk d (c + BitVec.ofNat 64 (32 * j)) → VecOk d' (c + BitVec.ofNat 64 (32 * j))) := fun j hj ↦
      vecVec_congr (ho.sub (by have := List.mem_range.mp hj; omega)) fun r hr' ↦
        hr r (List.mem_flatMap.mpr ⟨j, hj, hr'⟩)
    exact ⟨flatMap_congr fun j h ↦ (hj j h).1, flatMap_congr fun j h ↦ (hj j h).2.1,
      fun h j hj' ↦ (hj j (List.mem_range.mpr hj')).2.2 (h j hj')⟩
  mem := fun {d c} hok r hr ↦ by
    obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
    have hle : fieldOf d (c + BitVec.ofNat 64 (32 * j)) 2 ≤ fieldOf d (c + BitVec.ofNat 64 (32 * j)) 0 :=
      hok j (List.mem_range.mp hj)
    by_cases hz : fieldOf d (c + BitVec.ofNat 64 (32 * j)) 2 = 0
    · simp only [vecVecReads, hz, ↓reduceIte, List.not_mem_nil] at hr
    · simp only [vecVecReads, hz, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      refine ⟨by dsimp only; omega, List.mem_flatMap.mpr ⟨j, hj, List.mem_append_right _ ?_⟩⟩
      rw [vecFree_ne (by omega)]
      exact List.mem_singleton_self _

/-- **The output's layout**, for its caller. -/
theorem runVec2Lay : Lay 584 RunVec2Ok runVec2Free runVec2Reads where
  congr := fun {d d' c} ho hr ↦ by
    obtain ⟨a1, a2, a3⟩ := rowSetLay.congr (ho.sub (o := 48) (m := 184) (by decide))
      fun r h ↦ hr r (List.mem_append_left _ h)
    obtain ⟨b1, b2, b3⟩ := Seg.segLay.congr (ho.sub (o := 288) (m := 208) (by decide))
      fun r h ↦ hr r (List.mem_append_right _ h)
    have hv : ∀ o, o + 24 ≤ 584 → vecFree d' (c + BitVec.ofNat 64 o) = vecFree d (c + BitVec.ofNat 64 o) :=
      fun o h ↦ (ho.sub (o := o) (m := 24) h).vec (by decide)
    have hf : ∀ j < 2, fieldOf d' (c + BitVec.ofNat 64 240) j = fieldOf d (c + BitVec.ofNat 64 240) j :=
      fun j hj ↦ (ho.sub (o := 240) (m := 24) (by decide)).field (by omega)
    refine ⟨?_, ?_, fun h ↦ ⟨a3 h.1, b3 h.2⟩⟩
    · simp only [runVec2Free, optVecFree, ptrOf, hv 0 (by decide), hv 24 (by decide), hv 560 (by decide), a1, b1,
        hf 0 (by decide), hf 1 (by decide)]
    · simp only [runVec2Reads, a2, b2]
  mem := fun {d c} hok r hr ↦ by
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨h1, h2⟩ := rowSetLay.mem hok.1 r h
      refine ⟨h1, ?_⟩
      simp only [runVec2Free, List.mem_append]
      exact .inl (.inl (.inl (.inr h2)))
    · obtain ⟨h1, h2⟩ := Seg.segLay.mem hok.2 r h
      refine ⟨h1, ?_⟩
      simp only [runVec2Free, List.mem_append]
      exact .inl (.inr h2)

end

end ProverX64V3Clmul.DropGlue.RunVec2
