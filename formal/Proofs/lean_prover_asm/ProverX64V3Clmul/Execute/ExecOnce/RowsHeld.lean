module

public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverAsm.Heavy

/-!
# What the walk's rows are in memory (x86-64)

`rowsHeld` is the walk's kit's `Held` in bytes, with its laws (`HeldLaws`):

- the `RowSet` at `rw` holds the steps' rows and no other (`RowsHold`): each table as many rows as the
  steps have on it, each row's fields with the counts of the steps before it (`stepRows`);
- the `Vec<Lanes>` at `la` holds the Keccak steps' lane states and no other (`LanesHold`);
- the blocks are the two's.

The laws are proved, not assumed: the rows and the lane states appended leave the old ones' bytes, by
the blocks' apartness that the laws take (`Disjoint`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub)
open ProverAsm.Model.Trace (Emit esCnt esBc rowCounts rowCounts_length countsOf)

@[expose] public section

/-! ## The steps' rows -/

theorem stepRows_append (j : Nat) (es es' es'' : List Emit) :
    stepRows j es (es' ++ es'') = stepRows j es es' ++ stepRows j (es ++ es') es'' := by
  induction es' generalizing es with
  | nil => simp [stepRows]
  | cons e es' ih => simp only [List.cons_append, stepRows, ih, List.append_assoc, List.nil_append]

theorem stepRows_le {j : Nat} {es es' : List Emit} {i : Nat} {fs : List (Nat × Nat × Nat)}
    (h : (stepRows j es es')[i]? = some fs) : ∀ f ∈ fs, f.1 + f.2.1 ≤ rowBytes.getD j 0 := by
  have hm : fs ∈ stepRows j es es' := List.mem_of_getElem? h
  clear h
  induction es' generalizing es with
  | nil => simp [stepRows] at hm
  | cons e es' ih =>
    rw [stepRows, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · next hj =>
        rw [List.mem_singleton] at hm
        subst hm
        rw [← hj]
        exact rowFields_le e _ _
      · simp at hm
    · exact ih hm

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
  rw [rowSetBlocks_eq, e, List.flatMap_append, List.flatMap_cons, zip_get hl hj]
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

/-! ## The rows and the lane states in memory -/

/-- **The `RowSet` at `rw`, of shape `rh`, holds the steps `es`' rows** and no other: on each table as
many rows as the steps push on it, each row's fields in place. -/
def RowsHold (d : DataMem) (rw : BitVec 64) (rh : List RowsHdr) (es : List Emit) : Prop :=
  rh.length = 6 ∧ ∀ j < 6,
    RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) (stepRows j [] es).length ∧
      ∀ i fs, (stepRows j [] es)[i]? = some fs → ∀ f ∈ fs,
        WordAt d (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- **The lane states `ks` are at `p`**, 200 bytes each. -/
def LanesHold (d : DataMem) (p : BitVec 64) (ks : Array KeccakState) : Prop :=
  ∀ j (hj : j < ks.size) i (hi : i < 25),
    WordAt d (p + BitVec.ofNat 64 (lanesBytes * j + 8 * i)) 8 ks[j][i].toNat

/-- **The rows and the Keccak steps' lane states**: the `RowSet` at `rw` holds the steps `es`' rows, the
`Vec<Lanes>` at `la` the lane states `ks`, their blocks `bl`. -/
def RowsHeld (d : DataMem) (rw la : BitVec 64) (es : List Emit) (ks : Array KeccakState)
    (bl : List Region) : Prop :=
  ∃ rh hk, bl = rowSetBlocks rh ++ hk.block lanesBytes ∧ RowsHold d rw rh es ∧
    VecHdrAt d la hk ks.size ∧ LanesHold d hk.ptr ks

/-- `RowsHold` moves with the `RowSet`'s 192 bytes, its blocks kept. -/
theorem RowsHold.move {d d' : DataMem} {rw rw' : BitVec 64} {rh : List RowsHdr} {es : List Emit}
    (H : RowsHold d rw rh es)
    (hrw : ∀ i < 192, d'.get? (rw' + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) : RowsHold d' rw' rh es :=
  RowSetHolds.move (F := fun j ↦ stepRows j [] es) H (fun _ _ _ hi ↦ stepRows_le hi) hrw hb

/-- **The rows of `es'` appended** extend `RowsHold`. -/
theorem RowsHold.append {d d' : DataMem} {rw : BitVec 64} {rh rh' : List RowsHdr} {es es' : List Emit}
    (H : RowsHold d rw rh es) (A : RowsAppended d d' rw rh rh' es es')
    (hd : Disjoint ((rw, 192) :: rowSetBlocks rh)) (hd' : Disjoint ((rw, 192) :: rowSetBlocks rh')) :
    RowsHold d' rw rh' (es ++ es') := by
  obtain ⟨hl, H⟩ := H
  obtain ⟨n, -, ⟨hl', -⟩, hT, hK⟩ := A
  have hn : ∀ j < 6, n j = (stepRows j [] es).length := fun j hj ↦
    (rowsAt_unique (hT j hj).1 (H j hj).1).2
  have hdt : Disjoint (rowSetBlocks rh) :=
    ⟨fun r hr ↦ hd.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hd.2).2⟩
  have hdt' : Disjoint (rowSetBlocks rh') :=
    ⟨fun r hr ↦ hd'.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hd'.2).2⟩
  refine ⟨hl', fun j hj ↦ ?_⟩
  obtain ⟨hR, hF⟩ := H j hj
  obtain ⟨-, hR', hpre, hN⟩ := hT j hj
  rw [hn j hj] at hR' hN
  rw [stepRows_append, List.nil_append, List.length_append]
  refine ⟨hR', fun i fs hi f hf ↦ ?_⟩
  by_cases hil : i < (stepRows j [] es).length
  · -- An old row: its address and its bytes are kept.
    rw [List.getElem?_append_left hil] at hi
    obtain ⟨hc, -⟩ := hR.chunk hil
    have ha : rowAddr (tableHdr rh' j) (rowBytes.getD j 0) i = rowAddr (tableHdr rh j) (rowBytes.getD j 0) i := by
      rw [rowAddr_eq hc, rowAddr_eq (Nat.lt_of_lt_of_le hc hpre.length_le), hpre.getElem hc]
    rw [ha]
    refine WordAt.of_shift (hF i fs hi f hf) fun k hk ↦ ?_
    have hp := field_in (a := rowAddr (tableHdr rh j) (rowBytes.getD j 0) i) (stepRows_le hi f hf) hk
    obtain ⟨b, hbm, hpb⟩ := row_block hR hil hp
    rw [tableHdr_eq hl hj] at hbm
    have hbS := mem_rowSetBlocks hl hj (List.mem_append_right _ hbm)
    refine hK _ ⟨b, hbS, hpb⟩ fun t ht ↦ ⟨fun ⟨b', hb', hp'⟩ ↦ ?_, fun i' hi' hq ↦ ?_⟩
    · rw [tableHdr_eq hl ht] at hb'
      have hap := rowSet_apart hl hdt.2 ht hj hb' (.inr hbm)
      have n1 := hdt.1 _ (mem_rowSetBlocks hl ht (List.mem_append_left _ hb'))
      have n2 := hdt.1 _ hbS
      rw [inRange_nw_iff n1] at hp'
      rw [inRange_nw_iff n2] at hpb
      unfold Apart at hap
      omega
    · have hnt := hn t ht
      refine rows_off hl' hdt' hj ht hR' (hT t ht).2.1 (Nat.lt_of_lt_of_le hil (Nat.le_add_right _ _))
        (Nat.add_lt_add_left hi' _) ?_
        (by rw [ha]; exact hp) hq
      by_cases hjt : j = t
      · subst hjt; exact .inr (by omega)
      · exact .inl hjt
  · -- A new row.
    rw [List.getElem?_append_right (by omega)] at hi
    have := hN _ fs hi f hf
    rwa [show (stepRows j [] es).length + (i - (stepRows j [] es).length) = i by omega] at this

/-- **The walk's kit's `Held`, in bytes** (`RowsHeld`), its laws proved. -/
def rowsHeld : HeldLaws where
  Held := RowsHeld
  move := by
    rintro d d' rw rw' la es ks hb ⟨rh, hk, rfl, hR, hV, hL⟩ hrw hag
    refine ⟨rh, hk, rfl, hR.move hrw fun p ⟨b, hbm, hp⟩ ↦ hag p (.inr ⟨b, List.mem_append_left _ hbm, hp⟩),
      VecHdrAt.of_shift hV fun i hi ↦ hag _ (.inl (inRange_off0 hi)), fun j hj i hi ↦
      WordAt.of_shift (hL j hj i hi) fun k hk' ↦ hag _ (.inr ?_)⟩
    have hj' : j < hk.cap.toNat := Nat.lt_of_lt_of_le hj hV.2.2.2
    have := VecHdr.inBlock (h := hk) (size := lanesBytes) (j := 8 * i + k) hj'
      (by unfold lanesBytes; omega)
    rw [add_ofNat_ofNat, ← Nat.add_assoc, ← add_ofNat_ofNat] at this
    obtain ⟨b, hbm, hp⟩ := this
    exact ⟨b, List.mem_append_right _ hbm, hp⟩
  lanes := by
    rintro d d' rw la es ks new rb hk hk' ⟨rh, hk0, hbl, hR, hV, hL⟩ ⟨hV0, hV', hN, hO⟩ hrw hag
    obtain ⟨rfl, -⟩ := vecHdrAt_unique hV hV0
    obtain rfl := List.append_cancel_right hbl
    refine ⟨rh, hk', rfl, hR.move hrw hag, hV', fun j hj i hi ↦ ?_⟩
    rw [Array.size_append] at hj
    by_cases hjs : j < ks.size
    · rw [Array.getElem_append_left hjs]
      refine WordAt.of_shift (hL j hjs i hi) fun k hk ↦ ?_
      rw [add_ofNat_ofNat, add_ofNat_ofNat]
      refine hO _ ?_
      unfold lanesBytes
      omega
    · rw [Array.getElem_append_right (by omega)]
      have := hN (j - ks.size) (by omega) i hi
      rwa [show ks.size + (j - ks.size) = j by omega] at this
  rows := by
    rintro d d' rw la es es' ks rh rh' hb ⟨rh0, hk, hbl, hR, hV, hL⟩ A hd hd' hag
    obtain rfl : rh0 = rh := by
      obtain ⟨n, ⟨hl, -⟩, -, hT, -⟩ := A
      refine List.ext_getElem (hR.1.trans hl.symm) fun j h1 h2 ↦ ?_
      have hj : j < 6 := by rw [← hl]; exact h2
      have := (rowsAt_unique (hR.2 j hj).1 (hT j hj).1).1
      rwa [tableHdr_eq hR.1 hj, tableHdr_eq hl hj] at this
    obtain rfl := List.append_cancel_left hbl
    refine ⟨rh', hk, rfl, hR.append A hd hd',
      VecHdrAt.of_shift hV fun i hi ↦ hag _ (.inl (inRange_off0 hi)), fun j hj i hi ↦
      WordAt.of_shift (hL j hj i hi) fun k hk' ↦ hag _ (.inr ?_)⟩
    have hj' : j < hk.cap.toNat := Nat.lt_of_lt_of_le hj hV.2.2.2
    have := VecHdr.inBlock (h := hk) (size := lanesBytes) (j := 8 * i + k) hj'
      (by unfold lanesBytes; omega)
    rwa [add_ofNat_ofNat, ← Nat.add_assoc, ← add_ofNat_ofNat] at this

theorem rowsHeld_held : rowsHeld.Held = RowsHeld := rfl

#guard_axioms rowsHeld

end

end ProverX64V3Clmul.Execute.WalkMem
