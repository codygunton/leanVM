module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinVals
import ProverAsm.Heavy

/-!
# The rows and blocks that `finish` starts from (x86-64)

`FinLay` is what the segments' run leaves for `finish`: the outputs' layouts (`OutLay`), the run's rows and the steps' `Vec`, each in live blocks of
the call that are pairwise different. From it, for any `finish` whose sources are memory's (`srcOf`):

- `FinLay.vals`: each source value is a header's, a chunk's or a count of the layouts;
- `FinLay.finRows`: `FinRows`; the bounds on the tasks and the rows come from the room that live chunks take (`count_blocks`);
- `FinLay.finBlks`: `FinBlks`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr rowBytes)
open ProverX64V3Clmul.Pool.FinishCall (ASrc FinG SiteG outA)
open ProverX64V3Clmul.Trace.Append (Tbl centry chunksOf)
open ProverX64V3Clmul.Execute.SegRun (runBytes)

@[expose] public section

/-- **What the segments' run leaves for `finish`**: memory `d`, the runtime at `σ`, the blocks `bl` of the call's objects and `own` of the function;
`L` outputs from `base`, output `j` with the layout `OutLay` and the blocks `obl j`; the run's six tables of shape `rh` with `Nr tb` rows; the
steps' `Vec` `hk` of `nk`; the program's `pcs` instructions. -/
structure FinLay [Kraken.Labels] (c : Ctx) (σ : RtState) (d : DataMem) (bl own : List Region) (obl : Nat → List Region) (L : Nat) (base : BitVec 64)
    (rh : List RowsHdr) (Nr : Tbl → Nat) (hk : VecHdr) (nk : Nat) (hc hl : Nat → VecHdr) (X : Nat → Tbl → RowsHdr) (N : Nat → Tbl → Nat) (pcs : Nat)
    (n : Nat → Nat) (hd : Nat → List Region) : Prop where
  la : LiveApart σ d
  live : ∀ b ∈ bl ++ own, b ∈ σ.live
  disj : ∀ b ∈ bl, b ∉ own
  out : ∀ j < L, OutLay d (outA base j) (obl j) (hc j) (hl j) (X j) (N j) pcs (n j) (hd j)
  nodup : ((base, 584 * L) :: (List.range L).flatMap obl).Nodup
  own : ∀ b ∈ (base, 584 * L) :: (List.range L).flatMap obl, b ∈ own
  rhLen : rh.length = 6
  tabs : ∀ tb : Tbl, RowsAt d (c.ra + 48#64 + BitVec.ofNat 64 tb.H) (tableHdr rh tb.idx) (Nr tb)
  steps : VecHdrAt d c.la hk nk
  blNodup : (rowSetBlocks rh ++ hk.block 200).Nodup
  blMem : ∀ b ∈ rowSetBlocks rh ++ hk.block 200, b ∈ bl
  raNw : NoWrap c.ra runBytes
  al : ∀ j < L, RowsAligned d (outA base j + 48#64)
  pos : 0 < L
  pcs0 : 0 < pcs

/-- **A source's values are the layouts'.** -/
structure SrcVals (A : ASrc) (L : Nat) (rh : List RowsHdr) (Nr : Tbl → Nat) (hc : Nat → VecHdr) (X : Nat → Tbl → RowsHdr) (N : Nat → Tbl → Nat)
    (pcs : Nat) : Prop where
  start : ∀ tb, A.start tb = Nr tb
  hc0 : ∀ tb, A.hc0 tb = (tableHdr rh tb.idx).outer
  c0 : ∀ tb, A.c0 tb = (tableHdr rh tb.idx).chunks.length
  cp0 : ∀ tb i (hi : i < (tableHdr rh tb.idx).chunks.length), A.cp0 tb i = (tableHdr rh tb.idx).chunks[i].ptr
  op : ∀ j < L, A.op j = (hc j).ptr
  ol : ∀ j < L, A.ol j = pcs
  cp : ∀ tb, ∀ j < L, A.cp tb j = (X j tb).outer.ptr
  nc : ∀ tb, ∀ j < L, A.nc tb j = (X j tb).chunks.length
  src : ∀ tb, ∀ j < L, ∀ i (hi : i < (X j tb).chunks.length), A.src tb j i = (X j tb).chunks[i].ptr
  cl : ∀ tb, ∀ j < L, ∀ i < (X j tb).chunks.length, A.cl tb j i = min 16384 (N j tb - 16384 * i)

end

public section

/-! ## Lists -/

theorem ad_add (a : BitVec 64) (x k : Nat) : a + BitVec.ofNat 64 (x + k) = a + BitVec.ofNat 64 x + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The `RowSet`'s table `t`, with its rows' size. -/
theorem zip_tab {rh : List RowsHdr} (hl : rh.length = 6) {t : Nat} (ht : t < 6) : (rh.zip rowBytes)[t]? = some (tableHdr rh t, rowSize t) := by
  have h1 : t < rh.length := by omega
  have h2 : t < rowBytes.length := ht
  rw [List.getElem?_zip_eq_some]
  refine ⟨?_, ?_⟩
  · unfold WalkMem.tableHdr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rfl
  · rw [← rowBytes_getD ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- **Two tables of a `RowSet` have no block in common**, if the `RowSet`'s blocks are without repetition. -/
theorem tabs_disjoint {rh : List RowsHdr} (hl : rh.length = 6) (hn : (rowSetBlocks rh).Nodup) {t t' : Nat} (ht : t < 6) (ht' : t' < 6) (hne : t ≠ t')
    {b : Region} (hb : b ∈ (tableHdr rh t).blocks (rowSize t)) : b ∉ (tableHdr rh t').blocks (rowSize t') := by
  have hp := (List.nodup_flatMap.1 hn).2
  have hz : (rh.zip rowBytes).length = 6 := by
    rw [List.length_zip, hl]
    rfl
  have e : ∀ {t} (ht : t < 6), (rh.zip rowBytes)[t]'(by omega) = (tableHdr rh t, rowSize t) := fun ht ↦
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (zip_tab hl ht))
  have key : ∀ i j (hi : i < 6) (hj : j < 6), i < j → ∀ b, b ∈ (tableHdr rh i).blocks (rowSize i) → b ∈ (tableHdr rh j).blocks (rowSize j) → False :=
    fun i j hi hj hij b h1 h2 ↦ by
      have := List.pairwise_iff_getElem.1 hp i j (by omega) (by omega) hij
      rw [Function.onFun, e hi, e hj] at this
      exact this h1 h2
  intro hb'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key t t' ht ht' h b hb hb'
  · exact key t' t ht' ht h b hb' hb

/-- One table's blocks are without repetition. -/
theorem tab_nodup {rh : List RowsHdr} (hl : rh.length = 6) (hn : (rowSetBlocks rh).Nodup) {t : Nat} (ht : t < 6) :
    ((tableHdr rh t).blocks (rowSize t)).Nodup :=
  (List.nodup_flatMap.1 hn).1 _ (List.mem_of_getElem? (zip_tab hl ht))

theorem sum_le_mul {l : List Nat} {f g : Nat → Nat} {k : Nat} (h : ∀ x ∈ l, f x ≤ k * g x) : (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (.head _)
    have h2 := ih fun x hx ↦ h x (.tail _ hx)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem size_idx (tb : Tbl) : rowSize tb.idx = tb.kind.size := Pool.FinishCall.rowSize_idx tb

theorem cb_ge (tb : Tbl) : 2 ^ 18 ≤ tb.cb := by cases tb <;> decide

section
variable [Kraken.Labels] {c : Ctx} {σ : RtState} {d : DataMem} {bl own : List Region} {obl : Nat → List Region} {L : Nat} {base : BitVec 64}
  {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region}

namespace FinLay

/-! ## The outputs' blocks -/

theorem obl_nodup (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {j : Nat} (hj : j < L) : (obl j).Nodup :=
  (List.nodup_flatMap.1 (List.nodup_cons.1 h.nodup).2).1 j (List.mem_range.2 hj)

theorem obl_own (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {j : Nat} (hj : j < L) {b : Region} (hb : b ∈ obl j) : b ∈ own :=
  h.own b (.tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hb⟩))

/-- Two outputs have no block in common. -/
theorem obl_ne (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {i j : Nat} (hi : i < L) (hj : j < L) (hne : i ≠ j) {b : Region}
    (hb : b ∈ obl i) : b ∉ obl j := by
  have hp := (List.nodup_flatMap.1 (List.nodup_cons.1 h.nodup).2).2
  have key : ∀ i j, i < j → j < L → ∀ b, b ∈ obl i → b ∈ obl j → False := fun i j hij hj b h1 h2 ↦ by
    have := List.pairwise_iff_getElem.1 hp i j (by rw [List.length_range]; omega) (by rw [List.length_range]; exact hj) hij
    rw [Function.onFun, List.getElem_range, List.getElem_range] at this
    exact this h1 h2
  intro hb'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hj b hb hb'
  · exact key j i h hi b hb' hb

theorem live_own (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {b : Region} (hb : b ∈ own) : b ∈ σ.live :=
  h.live b (List.mem_append_right _ hb)

theorem live_bl (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {b : Region} (hb : b ∈ bl) : b ∈ σ.live :=
  h.live b (List.mem_append_left _ hb)

/-- The kinds of an output's blocks are in it, and no two have a block in common. -/
theorem kinds (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) {j : Nat} (hj : j < L) :
    (∀ b, b ∈ (hc j).block 4 ∨ b ∈ chunksOfTabs (X j) ∨ b ∈ (hl j).block 200 ∨ b ∈ hd j → b ∈ obl j) ∧ (chunksOfTabs (X j)).Nodup ∧
      (∀ b ∈ (hc j).block 4, b ∉ chunksOfTabs (X j) ∧ b ∉ (hl j).block 200 ∧ b ∉ hd j) ∧
      (∀ b ∈ chunksOfTabs (X j), b ∉ (hl j).block 200 ∧ b ∉ hd j) := by
  obtain ⟨z, hz⟩ := (h.out j hj).split
  have hn := hz.nodup_iff.1 (h.obl_nodup hj)
  obtain ⟨-, n1, d1⟩ := List.nodup_append.1 hn
  obtain ⟨n2, n3, d2⟩ := List.nodup_append.1 n1
  refine ⟨fun b hb ↦ hz.mem_iff.2 ?_, n2, fun b hb ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_⟩, fun b hb ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
  · simp only [List.mem_append]
    tauto
  · exact d1 b hb b (List.mem_append_left _ h') rfl
  · exact d1 b hb b (List.mem_append_right _ (List.mem_append_left _ h')) rfl
  · exact d1 b hb b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h'))) rfl
  · exact d2 b hb b (List.mem_append_left _ h') rfl
  · exact d2 b hb b (List.mem_append_right _ (List.mem_append_left _ h')) rfl

omit [Kraken.Labels] in
theorem tab_chunks {X : Tbl → RowsHdr} {tb : Tbl} {b : Region} (hb : b ∈ (X tb).chunks.flatMap (·.block tb.kind.size)) : b ∈ chunksOfTabs X :=
  List.mem_flatMap.2 ⟨tb, Pool.FinishCall.Tbl.mem_all tb, hb⟩

/-- Chunk `i` of output `j`'s table `tb` is a block of the output. -/
theorem chunk_obl (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) (tb : Tbl) {j : Nat} (hj : j < L) {i : Nat}
    (hi : i < (X j tb).chunks.length) : ((X j tb).chunks[i].ptr, tb.cb) ∈ chunksOfTabs (X j) :=
  tab_chunks (chunk_mem ((h.out j hj).tabs tb) tb hi)

/-! ## The source's values -/

/-- **The source that `finish` reads from memory has the layouts' values.** -/
theorem vals (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) :
    SrcVals (srcOf d (c.ra + 48#64) base L obl) L rh Nr hc X N pcs := by
  have T := fun tb ↦ tab_vals (h.tabs tb)
  have O := fun tb j (hj : j < L) ↦ tab_vals ((h.out j hj).tabs tb)
  have ecp : ∀ tb j, j < L → ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) = (X j tb).outer.ptr := fun tb j hj ↦ by
    rw [ad_add]
    exact congrArg VecHdr.ptr (O tb j hj).1
  have a24 : ∀ (a : BitVec 64) (k : Nat), a + 24#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (24 + k) := fun a k ↦ (ad_add a 24 k).symm
  refine ⟨fun tb ↦ ?_, fun tb ↦ (T tb).1, fun tb ↦ (T tb).2.1, fun tb i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ecp, fun tb j hj ↦ ?_,
    fun tb j hj i hi ↦ ?_, fun tb j hj i hi ↦ ?_⟩
  · show wordOf d (c.ra + 48#64 + BitVec.ofNat 64 (tb.H + 24)) 8 = _
    rw [ad_add]
    exact (T tb).2.2.1
  · show ptrAt d (centry (hdrAt d (c.ra + 48#64 + BitVec.ofNat 64 tb.H)).ptr i + 8#64) = _
    rw [(T tb).1]
    exact ptrAt_eq ((T tb).2.2.2 i hi).1
  · have hw := (h.out j hj).counts.2.1
    exact ptrAt_eq (a24 (outA base j) 8 ▸ hw)
  · have hw := (h.out j hj).counts.2.2.1
    exact (a24 (outA base j) 16 ▸ hw).2
  · show wordOf d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 = _
    rw [ad_add]
    exact (O tb j hj).2.1
  · show ptrAt d (ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) + BitVec.ofNat 64 (24 * i) + 8#64) = _
    rw [ecp tb j hj]
    exact ptrAt_eq ((O tb j hj).2.2.2 i hi).1
  · show wordOf d (ptrAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) + BitVec.ofNat 64 (24 * i) + 16#64) 8 = _
    rw [ecp tb j hj]
    exact ((O tb j hj).2.2.2 i hi).2.1.2

/-! ## How many rows -/

/-- **The outputs' chunks of one table are fewer than `2 ^ 46`.** -/
theorem chunks_lt (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) (tb : Tbl) :
    2 ^ 18 * ((List.range L).map fun j ↦ (X j tb).chunks.length).sum ≤ 2 ^ 64 := by
  have hb : ∀ j < L, ∀ b ∈ (X j tb).chunks.flatMap (·.block tb.kind.size), b ∈ obl j := fun j hj b hb ↦ (h.kinds hj).1 b (.inr (.inl (tab_chunks hb)))
  have hn : ((List.range L).flatMap fun j ↦ (X j tb).chunks.flatMap (·.block tb.kind.size)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun j hj ↦ (List.nodup_flatMap.1 (h.kinds (List.mem_range.1 hj)).2.1).1 tb (Pool.FinishCall.Tbl.mem_all tb), ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hne ↦ ?_) (List.nodup_range (n := L))
    exact fun b h1 h2 ↦ h.obl_ne (List.mem_range.1 hi) (List.mem_range.1 hj) hne (hb i (List.mem_range.1 hi) b h1) (hb j (List.mem_range.1 hj) b h2)
  have hc := count_blocks h.la hn (s := 2 ^ 18) (fun b hb' ↦ by
      obtain ⟨j, hj, hb'⟩ := List.mem_flatMap.1 hb'
      exact h.live_own (h.obl_own (List.mem_range.1 hj) (hb j (List.mem_range.1 hj) b hb'))) fun b hb' ↦ by
    obtain ⟨j, hj, hb'⟩ := List.mem_flatMap.1 hb'
    rw [chunks_map ((h.out j (List.mem_range.1 hj)).tabs tb) tb] at hb'
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb'
    exact cb_ge tb
  rw [List.length_flatMap] at hc
  refine le_trans (Nat.le_of_eq (congrArg (2 ^ 18 * ·) (congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)))) hc
  rw [chunks_map ((h.out j (List.mem_range.1 hj)).tabs tb) tb, List.length_map]

/-- The run's chunks of one table are fewer than `2 ^ 46`. -/
theorem run_lt (h : FinLay c σ d bl own obl L base rh Nr hk nk hc hl X N pcs n hd) (tb : Tbl) :
    2 ^ 18 * (tableHdr rh tb.idx).chunks.length ≤ 2 ^ 64 := by
  have ht : tb.idx < 6 := Nat.lt_succ_of_le tb.idx_le
  have hn := tab_nodup h.rhLen (List.nodup_append.1 h.blNodup).1 ht
  rw [size_idx] at hn
  have hn := (List.nodup_append.1 hn).2.1
  have hc := count_blocks h.la hn (s := 2 ^ 18) (fun b hb ↦ h.live_bl (h.blMem b (List.mem_append_left _ (tab_blocks h.rhLen ht (by
    rw [size_idx]
    exact List.mem_append_right _ hb))))) fun b hb ↦ by
    rw [chunks_map (h.tabs tb) tb] at hb
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb
    exact cb_ge tb
  rwa [chunks_map (h.tabs tb) tb, List.length_map] at hc

end FinLay

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinLay.vals
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinLay.chunks_lt
