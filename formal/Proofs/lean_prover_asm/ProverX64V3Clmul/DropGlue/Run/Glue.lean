module

public import ProverX64V3Clmul.DropGlue.RowSet.Spec

/-!
# A drop glue that drops a `RowSet` through its callee

What `drop_glue::<Run>` (a call of `drop_glue::<RowSet>`) and `drop_glue::<Execution>` (a tail call of
`drop_glue::<Trace>`) need of a callee drop's contract `GlueSpec`:

- `glue_callee`: the contract with the hole left alone (`GlueSpecH`) in the form
  `Shim.Drop.Tail.callDrop` takes (`Pre` of a frame without pushes, `cF`, and the rest, `GlueX`);
- `within_seg`: what the drop reads lies in one of the callee's blocks, when the block at its first
  byte is the callee's;
- `rowSet_congr`: a `RowSet`'s addresses and reads from memory that agrees with the entry's on the
  `RowSet` and on what its drop reads (`AgreeOn`), its rows within their capacities
  (`rowSetReads_mem`).
-/

namespace ProverX64V3Clmul.DropGlue

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End

@[expose] public section

/-- A callee drop's frame, as `Tail.callDrop` sees it: no pushes. -/
abbrev cF : Fr := ⟨0, 0, []⟩

/-- **What a callee drop's contract asks beyond `Pre`**: RDI its value at `c`, `ok`, the blocks `bl`
at the addresses it frees, none empty, and what it reads inside one of them. -/
def GlueX [Kraken.Labels] (ok : DataMem → BitVec 64 → Prop) (free : DataMem → BitVec 64 → List (BitVec 64))
    (reads : DataMem → BitVec 64 → List HeapBlock) (c : BitVec 64) (bl : List Blk) (m : MachineData) : Prop :=
  reg m .rdi = c ∧ ok m.dmem c ∧ bl.map (·.1) = free m.dmem c ∧ (∀ b ∈ bl, 0 < b.2) ∧
    ∀ r ∈ reads m.dmem c, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
def AgreeOn (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

end

public section

theorem cF_ok : cF.Ok := ⟨fun _ h ↦ absurd h List.not_mem_nil, Nat.le_refl _⟩

/-- **A callee drop's contract, in `Tail.callDrop`'s form**, its value at `c`, from `GlueSpecH` with
`Sc + 8` bytes of stack. -/
theorem glue_callee [Host] {entry : Label} {size : Nat} {ok : DataMem → BitVec 64 → Prop}
    {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List HeapBlock}
    {rt : Runtime} {Sc : Nat} (h : GlueSpecH entry size ok free reads rt (Sc + 8)) (c : BitVec 64)
    (bl : List Blk) (σ : RtState) :
    Spec (Kraken.label! entry) (fun m ↦ Pre cF rt Sc σ [(c, size)] bl m ∧ GlueX ok free reads c bl m)
      (fun m m' ↦ Post cF rt Sc σ bl m m' ∧ HoleKept m m') := by
  intro m ⟨V, hrdi, hok, hmap, hpos, hreads⟩
  subst hrdi
  exact h σ bl m ⟨hok, V.pre, V.df, fun q hq ↦ ⟨(V.obj q hq).1, (V.obj q hq).2.1, (V.obj q hq).2.2.1⟩,
    fun o ho ↦ (V.obj o ho).2.2.2, hmap, V.nodup, fun b hb ↦ ⟨V.live b hb, hpos b hb⟩,
    fun b hb i hi ↦ ⟨(V.blocks b hb i hi).2, (V.blocks b hb i hi).1⟩, hreads⟩

/-- **What a drop reads lies in a block of `seg`**, when it lies in a block of `bl` (live blocks,
apart, none empty) and starts at the address of one of `seg`'s, all `bl`'s: two live blocks that
share a byte are one. -/
theorem within_seg {σ : RtState} {bl seg : List Blk} (hdisj : LiveDisjoint σ) (hlive : ∀ b ∈ bl, b ∈ σ.live)
    (hpos : ∀ b ∈ bl, 0 < b.2) (hseg : ∀ b ∈ seg, b ∈ bl) {x : BitVec 64} {n : Nat} (hn : 0 < n)
    (hx : x ∈ seg.map (·.1)) (hb : ∃ b ∈ bl, Within x n b.1 b.2) : ∃ b ∈ seg, Within x n b.1 b.2 := by
  obtain ⟨bo, hbo, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hW⟩ := hb
  refine ⟨b, ?_, hW⟩
  by_cases hbb : b = bo
  · subst hbb
    exact hbo
  · exfalso
    have hap := apart_of_pairwise hdisj (hlive b hb) (hlive bo (hseg bo hbo)) hbb
    have := hpos bo (hseg bo hbo)
    unfold Within at hW
    unfold Apart at hap
    omega

theorem flatMap_range_congr {α : Type} {n : Nat} {f g : Nat → List α} (h : ∀ i < n, f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun i hi ↦ h i (by omega)]
    simp [h n (by omega)]

/-- Word `k` of the value at `a` from memory that agrees on it. -/
theorem fieldOf_congr {d d' : DataMem} {a : BitVec 64} {n k : Nat} (h : AgreeOn d d' a n) (hk : 8 * k + 8 ≤ n) :
    fieldOf d' a k = fieldOf d a k := by
  unfold fieldOf
  exact wordOf_eq_of fun i hi ↦ by rw [add_add_ofNat]; exact h _ (by omega)

theorem AgreeOn.sub {d d' : DataMem} {a : BitVec 64} {n o m : Nat} (h : AgreeOn d d' a n) (hm : o + m ≤ n) :
    AgreeOn d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [add_add_ofNat]
  exact h _ (by omega)

/-- **A `Vec`'s address** from memory that agrees on its capacity and buffer. -/
theorem vecFree_congr {d d' : DataMem} {a : BitVec 64} {n : Nat} (ho : AgreeOn d d' a n) (hn : 16 ≤ n) :
    vecFree d' a = vecFree d a := by
  have f0 := fieldOf_congr ho (k := 0) (by omega)
  have f1 := fieldOf_congr ho (k := 1) (by omega)
  have hp : ptrOf d' a 1 = ptrOf d a 1 := by simp only [ptrOf, f1]
  simp only [vecFree, f0, hp]

/-- **A `Vec<Vec<T>>`'s addresses and reads** from memory that agrees on its 24 bytes and on what its
drop reads. -/
theorem vecVec_congr {d d' : DataMem} {a : BitVec 64} (ho : AgreeOn d d' a 24)
    (hr : ∀ r ∈ vecVecReads d a, AgreeOn d d' r.1 r.2) :
    vecVecFree d' a = vecVecFree d a ∧ vecVecReads d' a = vecVecReads d a ∧ (VecOk d' a ↔ VecOk d a) := by
  have f0 := fieldOf_congr ho (k := 0) (by decide)
  have f1 := fieldOf_congr ho (k := 1) (by decide)
  have f2 := fieldOf_congr ho (k := 2) (by decide)
  have hp : ptrOf d' a 1 = ptrOf d a 1 := by simp only [ptrOf, f1]
  have hv : vecFree d' a = vecFree d a := vecFree_congr ho (by decide)
  have hel : ∀ i < fieldOf d a 2, vecFree d' (ptrOf d a 1 + BitVec.ofNat 64 (24 * i)) =
      vecFree d (ptrOf d a 1 + BitVec.ofNat 64 (24 * i)) := by
    intro i hi
    have hpos : fieldOf d a 2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    have hmem : (ptrOf d a 1, 24 * fieldOf d a 2) ∈ vecVecReads d a := by
      simp only [vecVecReads, hpos, ↓reduceIte, List.mem_singleton]
    have hR : AgreeOn d d' (ptrOf d a 1) (24 * fieldOf d a 2) := hr (ptrOf d a 1, 24 * fieldOf d a 2) hmem
    have hle : 24 * i + 24 ≤ 24 * fieldOf d a 2 := by omega
    exact vecFree_congr (AgreeOn.sub (o := 24 * i) (m := 24) hR hle) (by decide)
  have harr : arrayFree 24 (ptrOf d' a 1) (fieldOf d' a 2) (vecFree d') =
      arrayFree 24 (ptrOf d a 1) (fieldOf d a 2) (vecFree d) := by
    rw [hp, f2]
    exact flatMap_range_congr hel
  refine ⟨?_, by simp only [vecVecReads, f2, hp], by simp only [VecOk, f0, f2]⟩
  unfold vecVecFree
  rw [harr, hv]

/-- **A `RowSet`'s addresses and reads** from memory that agrees on its 184 bytes and on what its
drop reads. -/
theorem rowSet_congr {d d' : DataMem} {T : BitVec 64} (ho : AgreeOn d d' T 184)
    (hr : ∀ r ∈ rowSetReads d T, AgreeOn d d' r.1 r.2) :
    rowSetFree d' T = rowSetFree d T ∧ rowSetReads d' T = rowSetReads d T ∧
      (RowSetOk d' T ↔ RowSetOk d T) := by
  have hj : ∀ j < 6, vecVecFree d' (T + BitVec.ofNat 64 (32 * j)) = vecVecFree d (T + BitVec.ofNat 64 (32 * j)) ∧
      vecVecReads d' (T + BitVec.ofNat 64 (32 * j)) = vecVecReads d (T + BitVec.ofNat 64 (32 * j)) ∧
      (VecOk d' (T + BitVec.ofNat 64 (32 * j)) ↔ VecOk d (T + BitVec.ofNat 64 (32 * j))) := fun j hj ↦
    vecVec_congr (ho.sub (by omega)) fun r hr' ↦ hr r (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hr'⟩)
  exact ⟨flatMap_range_congr (n := 6) (f := fun j ↦ vecVecFree d' (T + BitVec.ofNat 64 (32 * j)))
      (g := fun j ↦ vecVecFree d (T + BitVec.ofNat 64 (32 * j))) fun j hj' ↦ (hj j hj').1,
    flatMap_range_congr (n := 6) (f := fun j ↦ vecVecReads d' (T + BitVec.ofNat 64 (32 * j)))
      (g := fun j ↦ vecVecReads d (T + BitVec.ofNat 64 (32 * j))) fun j hj' ↦ (hj j hj').2.1,
    ⟨fun h j hj' ↦ (hj j hj').2.2.mp (h j hj'), fun h j hj' ↦ (hj j hj').2.2.mpr (h j hj')⟩⟩

/-- **What a `RowSet`'s drop reads**, its rows within their capacities: a row's chunks' headers, not
empty, at the chunks' buffer, which the drop frees. -/
theorem rowSetReads_mem {d : DataMem} {T : BitVec 64} (hok : RowSetOk d T) {r : HeapBlock}
    (hr : r ∈ rowSetReads d T) : 0 < r.2 ∧ r.1 ∈ rowSetFree d T := by
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  have hj := List.mem_range.mp hj
  have hle : fieldOf d (T + BitVec.ofNat 64 (32 * j)) 2 ≤ fieldOf d (T + BitVec.ofNat 64 (32 * j)) 0 :=
    hok j hj
  by_cases hz : fieldOf d (T + BitVec.ofNat 64 (32 * j)) 2 = 0
  · simp only [vecVecReads, hz, ↓reduceIte, List.not_mem_nil] at hr
  · simp only [vecVecReads, hz, ↓reduceIte, List.mem_singleton] at hr
    subst hr
    refine ⟨by dsimp only; omega, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩⟩
    show _ ∈ vecVecFree d _
    refine List.mem_append_right _ ?_
    rw [RowSet.vecFree_ne (by omega)]
    exact List.mem_singleton_self _

end

end ProverX64V3Clmul.DropGlue
