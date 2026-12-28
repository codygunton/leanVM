module

public import ProverX64V3Clmul.Execute.WalkMem.CellStore
public import ProverX64V3Clmul.Execute.WalkMem.RowPush
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend
import ProverAsm.Heavy

/-!
# Two rows of a `RowSet` share no byte (x86-64)

`RowsAt.chunk`: a row's chunk and its block. `rows_off`: two rows of a `RowSet` whose blocks are apart share no byte.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub)

public section

/-! ## Two members of a list pairwise apart -/

/-- Two members of a pairwise list, `x` before `y`, are related. -/
theorem pairwise_of_sublist {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {x y : α} (hs : [x, y].Sublist l) : R x y := by
  have := h.sublist hs
  simpa using this

/-- `x` of the first list and `y` of the second, in order in their concatenation. -/
theorem sublist_pair_append {α : Type} {l1 l2 : List α} {x y : α} (hx : x ∈ l1) (hy : y ∈ l2) :
    [x, y].Sublist (l1 ++ l2) :=
  (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hy)

/-- `x` from the `i`th list and `y` from the `j`th, `i < j`, in order in the lists' `flatMap`. -/
theorem sublist_pair_flatMap {α β : Type} (f : α → List β) {l : List α} {i j : Nat}
    (hij : i < j) (hj : j < l.length) {x y : β} (hx : x ∈ f (l[i]'(by omega))) (hy : y ∈ f l[j]) :
    [x, y].Sublist (l.flatMap f) := by
  have e : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  rw [e, List.flatMap_append]
  refine sublist_pair_append ?_ ?_
  · exact List.mem_flatMap.mpr ⟨l[i]'(by omega), List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩, hx⟩
  · exact List.mem_flatMap.mpr ⟨l[j], List.mem_iff_getElem.mpr
      ⟨0, by simp [List.length_drop]; omega, by simp [List.getElem_drop]⟩, hy⟩

/-! ## The `RowSet`'s chunks -/

theorem rowAddr_eq {h : RowsHdr} {size i : Nat} (hi : i / chunkRows < h.chunks.length) :
    rowAddr h size i = h.chunks[i / chunkRows].ptr + BitVec.ofNat 64 (size * (i % chunkRows)) := by
  unfold rowAddr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Row `i < n`'s chunk, of capacity `CHUNK`. -/
theorem RowsAt.chunk {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n i : Nat} (H : RowsAt d a h n)
    (hi : i < n) : ∃ hc : i / chunkRows < h.chunks.length, ∀ size,
      (h.chunks[i / chunkRows].ptr, size * chunkRows) ∈ h.chunks[i / chunkRows].block size := by
  obtain ⟨-, -, hlen, hch⟩ := H
  have hc : i / chunkRows < h.chunks.length := by rw [hlen]; unfold chunkRows; omega
  have hcap := (hch _ hc).1
  have h0 : h.chunks[i / chunkRows].cap ≠ 0 := fun e ↦ by
    rw [e] at hcap; exact absurd hcap (by decide)
  exact ⟨hc, fun size ↦ by simp only [VecHdr.block, h0, ↓reduceIte, hcap, List.mem_singleton]⟩

/-- A table's blocks are a piece of the `RowSet`'s. -/
theorem blocks_sublist {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6) :
    ((rh[j]'(by omega)).blocks (rowBytes.getD j 0)).Sublist (rowSetBlocks rh) := by
  have hz : (rh.zip rowBytes).length = 6 := by simp [hl, rowBytes]
  have e : rh.zip rowBytes = (rh.zip rowBytes).take j ++ (rh.zip rowBytes)[j]'(by omega) ::
      (rh.zip rowBytes).drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  rw [show rowSetBlocks rh = (rh.zip rowBytes).flatMap fun p ↦ p.1.blocks p.2 from rfl, e, List.flatMap_append, List.flatMap_cons, zip_get hl hj]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- Two chunks of the `RowSet`, one before the other, are apart. -/
theorem chunk_apart_lt {rh : List RowsHdr} (hl : rh.length = 6)
    (hd : (rowSetBlocks rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {j k : Nat} (hj : j < 6) (hk : k < 6)
    {c c' : Nat} (hc : c < (rh[j]'(by omega)).chunks.length) (hc' : c' < (rh[k]'(by omega)).chunks.length)
    (h : j < k ∨ (j = k ∧ c < c')) {x y : Region}
    (hx : x ∈ ((rh[j]'(by omega)).chunks[c]).block (rowBytes.getD j 0))
    (hy : y ∈ ((rh[k]'(by omega)).chunks[c']).block (rowBytes.getD k 0)) : Apart x.1 x.2 y.1 y.2 := by
  have hz : (rh.zip rowBytes).length = 6 := by simp [hl, rowBytes]
  rcases h with h | ⟨rfl, h⟩
  · refine pairwise_of_sublist hd (sublist_pair_flatMap (l := rh.zip rowBytes)
      (fun p ↦ p.1.blocks p.2) h (by omega) ?_ ?_)
    · rw [zip_get hl hj]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hc, hx⟩)
    · rw [zip_get hl hk]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hc', hy⟩)
  · exact pairwise_of_sublist hd (((sublist_pair_flatMap
      (fun v : VecHdr ↦ v.block (rowBytes.getD j 0)) h hc' hx hy).trans (List.sublist_append_right _ _)).trans
        (blocks_sublist hl hj))

/-- **Two rows of the `RowSet` share no byte**, its blocks apart. -/
theorem rows_off {d : DataMem} {a a' : BitVec 64} {rh : List RowsHdr} (hl : rh.length = 6)
    (hd : Disjoint (rowSetBlocks rh)) {j k : Nat} (hj : j < 6) (hk : k < 6) {n n' i i' : Nat}
    (Rj : RowsAt d a (tableHdr rh j) n) (Rk : RowsAt d a' (tableHdr rh k) n') (hi : i < n) (hi' : i' < n')
    (hne : j ≠ k ∨ i ≠ i') {p : BitVec 64}
    (hp : InRange (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i) (rowBytes.getD j 0) p)
    (hq : InRange (rowAddr (tableHdr rh k) (rowBytes.getD k 0) i') (rowBytes.getD k 0) p) : False := by
  have hpos : ∀ j < 6, 0 < rowBytes.getD j 0 := by decide
  have hsj := hpos j hj
  have hsk := hpos k hk
  rw [tableHdr_eq hl hj] at Rj hp
  rw [tableHdr_eq hl hk] at Rk hq
  obtain ⟨hc, hbj⟩ := Rj.chunk hi
  obtain ⟨hc', hbk⟩ := Rk.chunk hi'
  rw [rowAddr_eq hc] at hp
  rw [rowAddr_eq hc'] at hq
  have hbj := hbj (rowBytes.getD j 0)
  have hbk := hbk (rowBytes.getD k 0)
  have mj := (blocks_sublist hl hj).subset (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.getElem_mem hc, hbj⟩))
  have mk := (blocks_sublist hl hk).subset (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.getElem_mem hc', hbk⟩))
  have nj := hd.1 _ mj
  have nk := hd.1 _ mk
  dsimp only at nj nk
  have fit : ∀ s x, s * (x % chunkRows) + s ≤ s * chunkRows := fun s x ↦ by
    have hm := Nat.mod_lt x (show 0 < chunkRows by decide)
    calc s * (x % chunkRows) + s = s * (x % chunkRows + 1) := (Nat.mul_succ ..).symm
      _ ≤ s * chunkRows := Nat.mul_le_mul_left _ hm
  rw [inRange_off_iff nj (fit _ _) hsj] at hp
  rw [inRange_off_iff nk (fit _ _) hsk] at hq
  have fj := fit (rowBytes.getD j 0) i
  have fk := fit (rowBytes.getD k 0) i'
  by_cases hs : j = k ∧ i / chunkRows = i' / chunkRows
  · obtain ⟨rfl, hs⟩ := hs
    have hii : i ≠ i' := hne.resolve_left fun h ↦ h rfl
    have hm : i % chunkRows ≠ i' % chunkRows := fun h ↦ hii (by
      rw [← Nat.div_add_mod i chunkRows, ← Nat.div_add_mod i' chunkRows, hs, h])
    simp only [hs] at hp
    rcases Nat.lt_or_gt_of_ne hm with h | h
    · have := Nat.mul_le_mul_left (rowBytes.getD j 0) h
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left (rowBytes.getD j 0) h
      rw [Nat.mul_succ] at this
      omega
  · have ha : Apart (rh[j]'(by omega)).chunks[i / chunkRows].ptr (rowBytes.getD j 0 * chunkRows)
        (rh[k]'(by omega)).chunks[i' / chunkRows].ptr (rowBytes.getD k 0 * chunkRows) := by
      by_cases hlt : j < k ∨ (j = k ∧ i / chunkRows < i' / chunkRows)
      · exact chunk_apart_lt hl hd.2 hj hk hc hc' hlt hbj hbk
      · have := chunk_apart_lt hl hd.2 hk hj hc' hc (by omega) hbk hbj
        exact this.symm
    unfold Apart at ha
    omega

end

#guard_axioms rows_off

end ProverX64V3Clmul.Execute.WalkMem
