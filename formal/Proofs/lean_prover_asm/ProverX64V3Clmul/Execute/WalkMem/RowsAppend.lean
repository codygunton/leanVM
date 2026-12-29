module

public import ProverX64V3Clmul.Execute.WalkMem.RowPush
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# One step's rows and lanes, from the kit's laws for many (x86-64)

`MemWalkKit.held_append` and `held_lanes_append` append any number of steps' rows and lane states. A
step of `walk::<Mem>` pushes one row (`RowsPushed`) and at most one lane state (`LanesPushed`):

- `RowsPushed.appended`: the row pushed is one step's rows appended, where the `RowSet`'s bytes and
  its blocks are apart before and after;
- `MemWalkKit.held_rows`, `MemWalkKit.held_lanes`: the kit's laws for one step.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.Hints (inRange_off inRange_sub)
open ProverAsm.Model.Trace (Emit esCnt esBc)

public section

theorem tableHdr_eq {rh : List RowsHdr} (hl : rh.length = 6) {j : Nat} (hj : j < 6) :
    tableHdr rh j = rh[j]'(by omega) := by
  have : j < rh.length := by omega
  simp [tableHdr, List.getD_eq_getElem?_getD, this]

/-- A row's byte is a chunk's block's. -/
theorem row_block {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n k size : Nat} (H : RowsAt d a h n) (hk : k < n)
    {p : BitVec 64} (hp : InRange (rowAddr h size k) size p) :
    ∃ b ∈ h.chunks.flatMap (·.block size), InRange b.1 b.2 p := by
  obtain ⟨-, -, hlen, hch⟩ := H
  have hi : k / chunkRows < h.chunks.length := by rw [hlen]; unfold chunkRows; omega
  have hc := (hch _ hi).1
  have h0 : h.chunks[k / chunkRows].cap ≠ 0 := fun e ↦ by
    rw [e] at hc; exact absurd hc (by decide)
  refine ⟨((h.chunks[k / chunkRows]).ptr, size * chunkRows),
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩, ?_⟩
  · simp only [VecHdr.block, h0, ↓reduceIte, hc, List.mem_singleton]
  · unfold rowAddr at hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp
    refine inRange_sub ?_ hp
    have hm := Nat.mod_lt k (show 0 < chunkRows by decide)
    calc size * (k % chunkRows) + size = size * (k % chunkRows + 1) := (Nat.mul_succ ..).symm
      _ ≤ size * chunkRows := Nat.mul_le_mul_left _ hm

/-- Two regions of a list apart share no byte. -/
theorem not_both_of_disjoint {x y : Region} {l : List Region} (h : Disjoint (x :: l)) (hy : y ∈ l)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ InRange y.1 y.2 p := fun hp' ↦ by
  have hx := h.1 x List.mem_cons_self
  have hy' := h.1 y (List.mem_cons_of_mem _ hy)
  have ha := (List.pairwise_cons.mp h.2).1 y hy
  rw [inRange_nw_iff hx] at hp
  rw [inRange_nw_iff hy'] at hp'
  unfold Apart at ha
  omega

/-- **A step's row pushed is one step's rows appended** (`RowsAppended`), where the `RowSet`'s bytes and
its blocks are apart, before and after. -/
theorem RowsPushed.appended {d d' : DataMem} {rw : BitVec 64} {rh rh' : List RowsHdr} {es : List Emit}
    {e : Emit} (h : RowsPushed d d' rw rh rh' (esCnt es) (esBc es) e)
    (hd : Disjoint ((rw, 192) :: rowSetBlocks rh)) (hd' : Disjoint ((rw, 192) :: rowSetBlocks rh')) :
    RowsAppended d d' rw rh rh' es [e] := by
  obtain ⟨n0, h1, h2, hj, h3, h4, h5, ⟨new, h6, -⟩, h8, h9⟩ := h
  generalize hje : tableOf e.ins = j at hj h3 h4 h5 h6 h8 h9
  have hl := h1.1
  have hl' := h2.1
  have hs : stepRows j es [e] = [rowFields e (ProverAsm.Model.Trace.rowCounts e (esCnt es)) (esBc es e.pc.toNat)] := by
    simp [stepRows, hje]
  have hs0 : ∀ i, i ≠ j → stepRows i es [e] = [] := fun i hi ↦ by
    simp [stepRows, hje, Ne.symm hi]
  have hall : ∀ i, ∃ n, i < 6 → RowsAt d (rw + BitVec.ofNat 64 (32 * i)) (tableHdr rh i) n ∧ (i = j → n = n0) := by
    intro i
    by_cases hij : i = j
    · subst hij; exact ⟨n0, fun _ ↦ ⟨h3, fun _ ↦ rfl⟩⟩
    · by_cases hi : i < 6
      · obtain ⟨n, hn⟩ := h1.2 i (by omega)
        exact ⟨n, fun _ ↦ ⟨by rw [tableHdr_eq hl hi]; exact hn, fun h ↦ absurd h hij⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
  choose N hN using hall
  have hNj : N j = n0 := (hN j hj).2 rfl
  -- The new row's byte is one of the new shape's blocks of table `j`.
  have hrow : ∀ {p}, InRange (rowAddr (tableHdr rh' j) (rowBytes.getD j 0) n0) (rowBytes.getD j 0) p →
      ∃ b ∈ (rh'[j]'(by omega)).chunks.flatMap (·.block (rowBytes.getD j 0)), InRange b.1 b.2 p := fun hp ↦ by
    rw [tableHdr_eq hl' hj] at hp h4
    exact row_block h4 (Nat.lt_succ_self _) hp
  have hdr : ∀ {i p}, i < 6 → InRange (rw + BitVec.ofNat 64 (32 * i)) 32 p → InRange rw 192 p := fun hi hp ↦
    inRange_sub (by omega) hp
  refine ⟨N, h1, h2, fun i hi ↦ ?_, fun p hp hx ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [hNj, hs]
      refine ⟨h3, h4, ⟨new, h6.symm⟩, fun k fs hk f hf ↦ ?_⟩
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact h8 f hf
      · simp at hk
    · have ht : tableHdr rh' i = tableHdr rh i := by
        simp only [tableHdr, List.getD_eq_getElem?_getD, h5 i hij]
      have e' : rh'[i]'(by omega) = rh[i]'(by omega) := by
        rw [← tableHdr_eq hl' hi, ht, tableHdr_eq hl hi]
      rw [hs0 i hij, ht]
      refine ⟨(hN i hi).1, rowsAt_of_agree (hN i hi).1 fun p hp ↦ ?_, List.prefix_refl _, fun k fs hk ↦ by
        simp at hk⟩
      rw [tableHdr_eq hl hi] at hp
      refine h9 p ?_ (fun hq ↦ ?_) (fun ⟨b, hb, hq⟩ ↦ ?_) fun hq ↦ ?_
      · rcases hp with hp | ⟨b, hb, hp⟩
        · exact .inl (hdr hi hp)
        · exact .inr ⟨b, mem_rowSetBlocks hl hi (List.mem_append_left _ hb), hp⟩
      · rcases hp with hp | ⟨b, hb, hp⟩
        · have hR0 : NoWrap rw 192 := hd.1 _ List.mem_cons_self
          rw [inRange_off_iff hR0 (by omega)] at hp hq
          omega
        · exact not_both_of_disjoint hd (mem_rowSetBlocks hl hi (List.mem_append_left _ hb)) (hdr hj hq) hp
      · rw [tableHdr_eq hl hj] at hb
        have hbm := mem_rowSetBlocks hl hj (List.mem_append_left _ hb)
        rcases hp with hp | ⟨b', hb', hp⟩
        · exact not_both_of_disjoint hd hbm (hdr hi hp) hq
        · have hap := rowSet_apart hl (List.pairwise_cons.mp hd.2).2 hi hj hb' (.inl ⟨hij, hb⟩)
          have hn1 := hd.1 _ (List.mem_cons_of_mem _ (mem_rowSetBlocks hl hi (List.mem_append_left _ hb')))
          have hn2 := hd.1 _ (List.mem_cons_of_mem _ hbm)
          rw [inRange_nw_iff hn1] at hp
          rw [inRange_nw_iff hn2] at hq
          unfold Apart at hap
          omega
      · obtain ⟨b, hb, hq⟩ := hrow hq
        have hbm := mem_rowSetBlocks hl' hj (List.mem_append_right _ hb)
        rcases hp with hp | ⟨b', hb', hp⟩
        · exact not_both_of_disjoint hd' hbm (hdr hi hp) hq
        · rw [← e'] at hb'
          have hap := rowSet_apart hl' (List.pairwise_cons.mp hd'.2).2 hi hj hb' (.inr hb)
          have hn1 := hd'.1 _ (List.mem_cons_of_mem _ (mem_rowSetBlocks hl' hi (List.mem_append_left _ hb')))
          have hn2 := hd'.1 _ (List.mem_cons_of_mem _ hbm)
          rw [inRange_nw_iff hn1] at hp
          rw [inRange_nw_iff hn2] at hq
          unfold Apart at hap
          omega
  · obtain ⟨hx1, hx2⟩ := hx j hj
    refine h9 p (.inr hp) (fun hq ↦ ?_) hx1 ?_
    · obtain ⟨b, hb, hp⟩ := hp
      exact not_both_of_disjoint hd hb (hdr hj hq) hp
    · have := hx2 0 (by rw [hs]; exact Nat.one_pos)
      rwa [Nat.add_zero, hNj] at this

/-- **A step's rows pushed** extend `Held`: `held_append` for one step. -/
theorem MemWalkKit.held_rows (K : MemWalkKit) (d d' : DataMem) (rw la : BitVec 64) (es : List Emit)
    (ks : Array KeccakState) (rh rh' : List RowsHdr) (hb : List Region) (e : Emit)
    (h : K.Held d rw la es ks (rowSetBlocks rh ++ hb)) (hp : RowsPushed d d' rw rh rh' (esCnt es) (esBc es) e)
    (hd : Disjoint ((rw, 192) :: rowSetBlocks rh)) (hd' : Disjoint ((rw, 192) :: rowSetBlocks rh'))
    (hag : ∀ p, InRange la 24 p ∨ InRegions hb p → d'.get? p = d.get? p) :
    K.Held d' rw la (es ++ [e]) ks (rowSetBlocks rh' ++ hb) :=
  K.held_append _ _ _ _ _ _ _ _ _ _ h (hp.appended hd hd') hd hd' hag

/-- **A step's Keccak lanes pushed** extend `Held`: `held_lanes_append` for one lane state, or nothing
changed. -/
theorem MemWalkKit.held_lanes (K : MemWalkKit) (d d' : DataMem) (rw la : BitVec 64) (es : List Emit)
    (ks ks' : Array KeccakState) (rb : List Region) (hk hk' : VecHdr)
    (h : K.Held d rw la es ks (rb ++ hk.block lanesBytes)) (hp : LanesPushed d d' la hk hk' ks ks')
    (hrw : ∀ i < 192, d'.get? (rw + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i))
    (hag : ∀ p, InRegions rb p → d'.get? p = d.get? p) :
    K.Held d' rw la es ks' (rb ++ hk'.block lanesBytes) := by
  rcases hp with ⟨rfl, rfl, hs⟩ | ⟨lanes, rfl, h1, h2, h3, h4⟩
  · refine K.held_move _ _ _ _ _ _ _ _ h hrw fun p hp ↦ ?_
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact hs p (.inl hp)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hag p ⟨b, hb, hp⟩
      · exact hs p (.inr ⟨b, hb, hp⟩)
  · rw [Array.push_eq_append] at h2 ⊢
    refine K.held_lanes_append _ _ _ _ _ _ _ _ _ _ h ⟨h1, h2, fun j hj i hi ↦ ?_, h4⟩ hrw hag
    obtain rfl : j = 0 := by simpa using hj
    exact h3 i hi

end

end ProverX64V3Clmul.Execute.WalkMem
