module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinLay
import ProverAsm.Heavy

/-!
# `finish`'s rows and blocks, from the segments' run's layout (x86-64)

`FinLay.finRows` and `FinLay.finBlks`: `finish`'s premises `FinRows` and `FinBlks`, for values `F` that memory gives (`F.A` is `srcOf`), from `FinLay`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks tableHdr)
open ProverX64V3Clmul.Pool.FinishCall (ASrc FinG SiteG outA)
open ProverX64V3Clmul.Trace.Append (Tbl centry chunksOf)
open ProverX64V3Clmul.Execute.SegRun (runBytes)

public section

variable [Kraken.Labels] {c : Ctx} {F : FinG} {bl own : List Region} {obl : Nat → List Region}
  {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region}

namespace FinLay

/-- The `RowSet`'s 192 bytes do not wrap around. -/
theorem rowsNw (h : FinLay c F.σ F.d bl own obl F.L F.base rh Nr hk nk hc hl X N pcs n hd) : NoWrap (c.ra + 48#64) 192 := by
  have h1 := h.raNw
  unfold NoWrap SegRun.runBytes at h1
  unfold NoWrap
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A `Vec`'s buffer is empty or a live block. -/
theorem outer_run (h : FinLay c F.σ F.d bl own obl F.L F.base rh Nr hk nk hc hl X N pcs n hd) (tb : Tbl) {b : Region}
    (hb : b ∈ (tableHdr rh tb.idx).blocks tb.kind.size) : b ∈ rowSetBlocks rh :=
  tab_blocks h.rhLen (Nat.lt_succ_of_le tb.idx_le) (by rw [size_idx]; exact hb)

/-- **`FinRows`**: the words that `RowSet::append` reads, and the bounds on the rows. -/
theorem finRows (h : FinLay c F.σ F.d bl own obl F.L F.base rh Nr hk nk hc hl X N pcs n hd) (hr : F.rows = c.ra + 48#64)
    (hA : F.A = srcOf F.d (c.ra + 48#64) F.base F.L obl) : F.FinRows := by
  have V := h.vals
  rw [← hA] at V
  have T := fun tb ↦ tab_vals (h.tabs tb)
  have O := fun tb j (hj : j < F.L) ↦ tab_vals ((h.out j hj).tabs tb)
  have ew : ∀ tb j c', j < F.L → (F.A.Q F.base F.L 0 tb).vec j c' = centry (X j tb).outer.ptr c' := fun tb j c' hj ↦ by
    show F.A.cp tb j + BitVec.ofNat 64 (24 * c') = _
    rw [V.cp tb j hj]
    rfl
  have hnc : ∀ tb, (F.A.Q F.base F.L 0 tb).chunksBefore F.L = ((List.range F.L).map fun j ↦ (X j tb).chunks.length).sum := fun tb ↦
    congrArg List.sum (List.map_congr_left fun j hj ↦ V.nc tb j (List.mem_range.1 hj))
  refine
    { sfNw := by rw [hr]; exact h.rowsNw
      vec := fun tb ↦ ?_
      clen := fun tb ↦ ?_
      len := fun tb ↦ ?_
      c0cap := fun tb ↦ ?_
      cap63 := fun tb ↦ ?_
      c0le := fun tb ↦ ?_
      ptrs := fun tb i hi ↦ ?_
      op := fun j hj ↦ ?_
      ol := fun j hj ↦ ?_
      cp := fun tb j hj ↦ ?_
      nc := fun tb j hj ↦ ?_
      cl := fun tb j hj i hi ↦ ?_
      srcW := fun tb j hj i hi ↦ ?_
      tasks := fun tb ↦ ?_
      rowsLt := fun tb ↦ ?_ }
  · rw [hr, V.hc0]
    exact ⟨(h.tabs tb).1.1, (h.tabs tb).1.2.1⟩
  · rw [hr, V.c0]
    exact (h.tabs tb).1.2.2.1
  · rw [hr, V.start, ad_add]
    exact (h.tabs tb).2.1
  · rw [V.c0, V.hc0]
    exact (h.tabs tb).1.2.2.2
  · rw [V.hc0]
    by_cases h0 : (tableHdr rh tb.idx).outer.cap = 0
    · rw [h0]
      decide
    · exact Nat.lt_trans (h.la.2.2 _ (h.live_bl (h.blMem _ (List.mem_append_left _ (h.outer_run tb (List.mem_append_left _ (mem_vecBlock _ 24 h0))))))).2.2.2.1 (by decide)
  · rw [V.c0, V.start]
    refine Nat.le_of_eq ((h.tabs tb).2.2.1.trans ?_)
    show (Nr tb + 16384 - 1) / 16384 = (Nr tb + 16383) / 16384
    omega
  · rw [V.c0] at hi
    rw [V.hc0, V.cp0 tb i hi]
    exact ((T tb).2.2.2 i hi).1
  · have hw := (h.out j hj).counts.2.1
    rw [V.op j hj, show outA F.base j + 32#64 = outA F.base j + 24#64 + 8#64 from ad_add _ 24 8]
    exact hw
  · have hw := (h.out j hj).counts.2.2.1
    rw [V.ol j hj, show outA F.base j + 40#64 = outA F.base j + 24#64 + 16#64 from ad_add _ 24 16]
    exact hw
  · rw [V.cp tb j hj, ad_add]
    exact ((h.out j hj).tabs tb).1.2.1
  · rw [V.nc tb j hj, ad_add]
    exact ((h.out j hj).tabs tb).1.2.2.1
  · rw [V.nc tb j hj] at hi
    rw [V.cl tb j hj i hi, ew tb j i hj]
    exact ((O tb j hj).2.2.2 i hi).2.1
  · rw [V.nc tb j hj] at hi
    rw [V.src tb j hj i hi, ew tb j i hj]
    exact ((O tb j hj).2.2.2 i hi).1
  · rw [hnc]
    have := h.chunks_lt tb
    omega
  · have h1 := h.chunks_lt tb
    have h2 := h.run_lt tb
    have h3 := (h.tabs tb).2.2.1
    have h4 : (F.A.Q F.base F.L 0 tb).rowsBefore F.L 0 ≤ 16384 * ((List.range F.L).map fun j ↦ (X j tb).chunks.length).sum := by
      unfold Trace.Append.Parts.rowsBefore
      rw [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      refine sum_le_mul fun j hj ↦ ?_
      have hj := List.mem_range.1 hj
      unfold Trace.Append.Parts.partRows
      have hle : ((List.range (F.A.nc tb j)).map (F.A.cl tb j)).sum ≤ 16384 * ((List.range (F.A.nc tb j)).map fun _ ↦ 1).sum :=
        sum_le_mul fun i hi ↦ by
          have hi := List.mem_range.1 hi
          rw [V.nc tb j hj] at hi
          rw [V.cl tb j hj i hi]
          omega
      rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_one] at hle
      exact V.nc tb j hj ▸ hle
    rw [V.start]
    have h3 : (tableHdr rh tb.idx).chunks.length = (Nr tb + 16384 - 1) / 16384 := h3
    omega

/-- **`FinBlks`**: the blocks of the `RowSet` and of the outputs, and what is in them. `hlines`: no block of the call is a scratch's. -/
theorem finBlks (h : FinLay c F.σ F.d bl own obl F.L F.base rh Nr hk nk hc hl X N pcs n hd)
    (hA : F.A = srcOf F.d (c.ra + 48#64) F.base F.L obl) (h0 : F.h0 = hk) (hlines : ∀ b ∈ bl ++ own, ∀ i < F.T, b ≠ lineBlock (F.lines i)) :
    F.FinBlks := by
  have V := h.vals
  rw [← hA] at V
  have eBs : F.A.Bs = (F.base, 584 * F.L) :: (List.range F.L).flatMap obl := by rw [hA]; rfl
  have sfT : ∀ tb, ∀ b ∈ F.A.sfBlk tb, b ∈ (tableHdr rh tb.idx).blocks tb.kind.size := fun tb b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · rw [V.hc0] at hb
      exact List.mem_append_left _ hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      have hi := List.mem_range.1 hi
      rw [V.c0] at hi
      rw [V.cp0 tb i hi]
      exact List.mem_append_right _ (chunk_mem (h.tabs tb) tb hi)
  have sfR : ∀ b ∈ F.A.sfBlks, b ∈ rowSetBlocks rh := fun b hb ↦ by
    obtain ⟨tb, -, hb⟩ := List.mem_flatMap.1 hb
    exact h.outer_run tb (sfT tb b hb)
  have sfBl : ∀ b ∈ F.A.sfBlks, b ∈ bl := fun b hb ↦ h.blMem b (List.mem_append_left _ (sfR b hb))
  have BsOwn : ∀ b ∈ F.A.Bs, b ∈ own := fun b hb ↦ h.own b (eBs ▸ hb)
  have oBs : ∀ {j}, j < F.L → ∀ b ∈ obl j, b ∈ F.A.Bs := fun hj b hb ↦ by
    rw [eBs]
    exact .tail _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 hj, hb⟩)
  have hm : ∀ b ∈ F.A.sfBlks ++ F.A.Bs, b ∈ bl ++ own := fun b hb ↦ (List.mem_append.1 hb).elim (fun hb ↦ List.mem_append_left _ (sfBl b hb))
    fun hb ↦ List.mem_append_right _ (BsOwn b hb)
  have idx6 : ∀ tb : Tbl, tb.idx < 6 := fun tb ↦ Nat.lt_succ_of_le tb.idx_le
  -- the outputs' array
  have aBs : (F.base, 584 * F.L) ∈ F.A.Bs := by rw [eBs]; exact .head _
  have aEnd := (h.la.2.2 _ (h.live_own (BsOwn _ aBs))).2.2.2.2.2
  dsimp only at aEnd
  have rsPos : ∀ (tb : Tbl) j, j < F.L → (outA F.base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)).toNat = F.base.toNat + (584 * j + 48 + (tb.H + 8)) ∧
      584 * j + 48 + (tb.H + 8) + 16 ≤ 584 * F.L := fun tb j hj ↦ by
    have hH := tb.H_le
    have hle : 584 * (j + 1) ≤ 584 * F.L := Nat.mul_le_mul_left _ hj
    refine ⟨?_, by omega⟩
    show (F.base + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 48 + BitVec.ofNat 64 (tb.H + 8)).toNat = _
    rw [← ad_add, ← ad_add, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  -- the chunks' `Vec`s' buffers
  have outerB : ∀ (tb : Tbl) j, j < F.L → (X j tb).outer.cap ≠ 0 → ((X j tb).outer.ptr, 24 * (X j tb).outer.cap.toNat) ∈ obl j := fun tb j hj h0 ↦
    (h.kinds hj).1 _ (.inr (.inr (.inr ((h.out j hj).outer tb _ (mem_vecBlock _ 24 h0)))))
  have al := fun (tb : Tbl) j (hj : j < F.L) ↦ h.al j hj tb.idx (idx6 tb) _ _ ((h.out j hj).tabs tb)
  have capLe := fun (tb : Tbl) j (hj : j < F.L) ↦ ((h.out j hj).tabs tb).1.2.2.2
  refine
    { live := fun b hb ↦ h.live b (hm b hb)
      steps := fun b hb hs ↦ ?_
      lines := fun b hb ↦ hlines b (hm b hb)
      sfApart := fun tb t hne b hb hb' ↦ ?_
      chunkNe := fun tb i hi e ↦ ?_
      chunkInj := fun tb i i' hi hi' hne e ↦ ?_
      bsOther := fun b hb hb' ↦ h.disj b (sfBl b hb') (BsOwn b hb)
      rsNw := fun tb j hj ↦ ?_
      vecNw := fun tb j hj ↦ ?_
      rsB := fun tb j hj ↦ ⟨_, aBs, ?_⟩
      vecB := fun tb j hj i hi ↦ ?_
      srcB := fun tb j hj i hi ↦ ?_
      offsB := fun tb j hj i hi ↦ ?_ }
  · rw [h0] at hs
    rcases List.mem_append.1 hb with hb | hb
    · exact (List.nodup_append.1 h.blNodup).2.2 b (sfR b hb) b hs rfl
    · exact h.disj b (h.blMem b (List.mem_append_right _ hs)) (BsOwn b hb)
  · have h1 := sfT tb b hb
    have h2 := sfT t b hb'
    rw [← size_idx] at h1 h2
    exact tabs_disjoint h.rhLen (List.nodup_append.1 h.blNodup).1 (idx6 tb) (idx6 t) (fun e ↦ hne (by revert e; cases tb <;> cases t <;> decide)) h1 h2
  · -- a chunk is not the chunks' buffer
    rw [V.c0] at hi
    rw [V.cp0 tb i hi, V.hc0] at e
    have hn := tab_nodup h.rhLen (List.nodup_append.1 h.blNodup).1 (idx6 tb)
    rw [size_idx] at hn
    have hc := (h.tabs tb).1.2.2.2
    have h0 : (tableHdr rh tb.idx).outer.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hc
      exact absurd (Nat.lt_of_lt_of_le hi hc) (Nat.not_lt_zero _)
    exact (List.nodup_append.1 hn).2.2 _ (mem_vecBlock _ 24 h0) _ (chunk_mem (h.tabs tb) tb hi) e.symm
  · rw [V.c0] at hi hi'
    rw [V.cp0 tb i hi, V.cp0 tb i' hi'] at e
    have hn := tab_nodup h.rhLen (List.nodup_append.1 h.blNodup).1 (idx6 tb)
    rw [size_idx] at hn
    have hn := (List.nodup_append.1 hn).2.1
    rw [chunks_map (h.tabs tb) tb] at hn
    refine hne ((hn.getElem_inj_iff (hi := by rw [List.length_map]; exact hi) (hj := by rw [List.length_map]; exact hi')).1 ?_)
    rw [List.getElem_map, List.getElem_map, e]
  · obtain ⟨e, h1⟩ := rsPos tb j hj
    unfold NoWrap
    omega
  · rw [V.cp tb j hj, V.nc tb j hj]
    have h1 := capLe tb j hj
    have h8 := (al tb j hj).1.2
    have hlt := (X j tb).outer.ptr.isLt
    unfold NoWrap
    by_cases h0 : (X j tb).outer.cap = 0
    · have e0 : (X j tb).outer.cap.toNat = 0 := by rw [h0]; rfl
      omega
    · have := (h.la.2.2 _ (h.live_own (h.obl_own hj (outerB tb j hj h0)))).2.2.2.2.2
      dsimp only at this
      omega
  · obtain ⟨e, h1⟩ := rsPos tb j hj
    unfold InBlock
    dsimp only
    omega
  · rw [V.nc tb j hj] at hi
    have h1 := capLe tb j hj
    have h0 : (X j tb).outer.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at h1
      exact absurd (Nat.lt_of_lt_of_le hi h1) (Nat.not_lt_zero _)
    have hb := outerB tb j hj h0
    have hlt := (h.la.2.2 _ (h.live_own (h.obl_own hj hb))).2.2.2.2.2
    dsimp only at hlt
    refine ⟨_, oBs hj _ hb, ?_⟩
    show InBlock _ (F.A.cp tb j + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 8) 16
    rw [V.cp tb j hj, ← ad_add]
    unfold InBlock
    dsimp only
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [V.nc tb j hj] at hi
    refine ⟨_, oBs hj _ ((h.kinds hj).1 _ (.inr (.inl (h.chunk_obl tb hj hi)))), ?_⟩
    rw [V.src tb j hj i hi, V.cl tb j hj i hi]
    refine ⟨Nat.le_refl _, Nat.add_le_add_left ?_ _⟩
    exact (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)).trans (Nat.le_of_eq (Nat.mul_comm _ 16384))
  · have hv := (h.out j hj).counts.2.2.2
    have h0 : (hc j).cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hv
      exact absurd (Nat.lt_of_lt_of_le h.pcs0 hv) (Nat.not_lt_zero _)
    refine ⟨_, oBs hj _ ((h.kinds hj).1 _ (.inl (mem_vecBlock _ 4 h0))), ?_⟩
    rw [V.op j hj, V.ol j hj]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _⟩

end FinLay

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinLay.finRows
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinLay.finBlks
