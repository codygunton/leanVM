module

public import ProverX64V3Clmul.Execute.SegRun.Worker.FixupsHeap

/-!
# What a heap's output's fixups read lies in its slot, its blocks and the read-only data

NOT A CLOSED WORKER LINK (WorkerSite-10c3): `SegFixupsReads` of the output of a heap (`HeapParts`), as
`FixupsHeap.heapParts_fixupsAt` builds it: its slot's words (the fixups' `Vec`, the overlay's header, the
rows' chunk vectors) are inside the output's `outBytes`; the fixups and the chunk entries are in the blocks
`heapBlocks`; the overlay's buckets and control bytes are in its block (`mask ≠ 0`), or, for the empty
overlay, its control bytes are hashbrown's static group, among the read-only data `ro` (`emptyCtrls`).
The blocks end below `2 ^ 64` (`hlow`, from the runtime's `LiveMapped`), so none of their bytes is the
last address (`FixupsInv.low`). The consumer must show the same of `ro`'s bytes (a static image fact,
named at the consumer).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Segments (Segment)
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Kit

@[expose] public section

/-- A range inside a longer one that starts earlier. -/
theorem inRange_of_add {o q : BitVec 64} {k n m : Nat} (h : InRange (o + BitVec.ofNat 64 k) n q)
    (hk : k + n ≤ m) (hm : m < 2 ^ 64) : InRange o m q := by
  unfold InRange at h ⊢
  bv_omega

/-- A range inside a block that ends at `ctrl`, from a bucket `B` bytes below it (`A` below `2 ^ 64`:
`B ≤ A` and `A - B + n ≤ L` do not bound `A`). -/
theorem inRange_below {ctrl q : BitVec 64} {A B n L : Nat}
    (h : InRange (ctrl - BitVec.ofNat 64 B) n q) (hBA : B ≤ A) (hn : A - B + n ≤ L)
    (hL : L < 2 ^ 64) (_hA : A < 2 ^ 64) : InRange (ctrl - BitVec.ofNat 64 A) L q := by
  have e : ctrl - BitVec.ofNat 64 B = (ctrl - BitVec.ofNat 64 A) + BitVec.ofNat 64 (A - B) := by
    bv_omega
  rw [e] at h
  exact inRange_of_add h (by omega) hL

/-- **The output's fixups read only its slot, its blocks and the read-only data.** -/
theorem heapParts_reads [Kraken.Labels] {ro : List Region} {d : DataMem} {o : BitVec 64} {g : Segment}
    {ks : Array KeccakState} {hs hc : VecHdr} {x : SegTables} {h : SegHdrs} {rs : Nat → RowTable}
    {lb : List Region} (hseg : SegAt d (o + 288#64) x g)
    (hP : HeapParts loopKit d o (o + 288#64) (o + 560#64) g ks x h rs lb)
    (hlow : ∀ b ∈ heapBlocks hs hc h rs lb, b.1.toNat + b.2 < 2 ^ 64)
    (hE : ∀ e ∈ emptyCtrls h, ∀ p, InRange e 16 p → InRegions ro p) {q : BitVec 64}
    (hq : SegFixupsReads o x.fixups.ptr x.overCtrl g.fixups.size x.over.mask (rowCp rs) (rowNch rs) q) :
    InRange o outBytes q ∨ InRegions (heapBlocks hs hc h rs lb) q ∨ InRegions ro q := by
  have hx : h.x = x := hP.hx
  have h584 : outBytes = 584 := rfl
  have hslot : ∀ {k n : Nat}, InRange (o + BitVec.ofNat 64 k) n q → k + n ≤ 584 →
      InRange o outBytes q ∨ InRegions (heapBlocks hs hc h rs lb) q ∨ InRegions ro q :=
    fun hh hk ↦ .inl (inRange_of_add (m := outBytes) hh (by omega) (by rw [h584]; norm_num))
  -- the overlay's block, when it is allocated
  have hbOver : x.over.mask ≠ 0 → (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1)),
      48 * (x.over.mask + 1) + x.over.mask + 1 + 16) ∈ heapBlocks hs hc h rs lb := fun hm ↦ by
    have hbl := block_of_dvd (size := 48) (ctrl := x.overCtrl) (mask := x.over.mask) (by norm_num) hm
    have hmem : (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1)),
        48 * (x.over.mask + 1) + x.over.mask + 1 + 16) ∈
        ProverAsm.Runtime.HashTable.block 48 x.overCtrl x.over.mask := by
      rw [hbl]; exact List.mem_singleton_self _
    simp only [heapBlocks, SegHdrs.blocks, hx, List.mem_append]
    tauto
  have hLo : x.over.mask ≠ 0 → 48 * (x.over.mask + 1) + x.over.mask + 1 + 16 < 2 ^ 64 := fun hm ↦ by
    have h' : (x.overCtrl - BitVec.ofNat 64 (48 * (x.over.mask + 1))).toNat +
      (48 * (x.over.mask + 1) + x.over.mask + 1 + 16) < 2 ^ 64 := hlow _ (hbOver hm)
    omega
  rcases hq with h1 | h2 | ⟨tb, htb, h3⟩ | ⟨i, hi, h4⟩ | ⟨j, hj, h5⟩ | ⟨hm, i, hi, h6⟩ |
      ⟨tb, htb, c, hc', h7⟩
  · exact hslot (k := 320) h1 (by omega)
  · exact hslot (k := 408) h2 (by omega)
  · exact hslot (k := 56 + 32 * tb) h3 (by omega)
  · -- a fixup's bytes: in the fixups' buffer
    right; left
    have hle := hseg.fixups.2.2.2
    have hcap : x.fixups.cap ≠ 0 := by
      intro h0
      have : x.fixups.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hmem : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈ heapBlocks hs hc h rs lb := by
      have hb : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈ x.fixups.block 12 := by
        rw [VecHdr.block, ite_eq_right hcap]
        exact List.mem_singleton_self _
      unfold heapBlocks SegHdrs.blocks
      rw [hx]
      simp only [List.mem_append, hb, true_or, or_true]
    have hL : 12 * x.fixups.cap.toNat < 2 ^ 64 := by
      have h' : x.fixups.ptr.toNat + 12 * x.fixups.cap.toNat < 2 ^ 64 := hlow _ hmem
      omega
    exact ⟨_, hmem, inRange_of_add h4 (by omega) hL⟩
  · -- the overlay's control bytes
    by_cases hm : x.over.mask = 0
    · right; right
      apply hE x.overCtrl (by simp [emptyCtrls, hx, hm]) q
      rw [h5]
      unfold InRange
      have : j < 16 := by omega
      bv_omega
    · right; left
      have hL := hLo hm
      refine ⟨_, hbOver hm, ?_⟩
      rw [h5]
      unfold InRange
      bv_omega
  · -- a bucket's key or delta
    right; left
    have hm' : x.over.mask ≠ 0 := by omega
    have hL := hLo hm'
    refine ⟨_, hbOver hm', ?_⟩
    rcases h6 with h6 | h6
    · unfold bucketAt at h6
      exact inRange_below h6 (by omega) (by omega) hL (by omega)
    · unfold bucketAt at h6
      have e : x.overCtrl - BitVec.ofNat 64 (48 * (i + 1)) + 44#64 =
          x.overCtrl - BitVec.ofNat 64 (48 * (i + 1) - 44) := by bv_omega
      rw [e] at h6
      exact inRange_below h6 (by omega) (by omega) hL (by omega)
  · -- a chunk's entry in the rows' chunk `Vec`
    right; left
    simp only [rowCp, rowNch, ite_eq_left htb] at h7 hc'
    have hrt := hP.rows tb htb
    have hlen := hrt.outer.2.2.2
    have hcap : (rs tb).outer.cap ≠ 0 := by
      intro h0
      have : (rs tb).outer.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hmemR : ((rs tb).outer.ptr, 24 * (rs tb).outer.cap.toNat) ∈ rowBlocks rs :=
      List.mem_flatMap.mpr ⟨tb, List.mem_range.mpr htb, by
        have hb : ((rs tb).outer.ptr, 24 * (rs tb).outer.cap.toNat) ∈ (rs tb).outer.block 24 := by
          rw [VecHdr.block, ite_eq_right hcap]
          exact List.mem_singleton_self _
        exact List.mem_append_left _ hb⟩
    have hmem : ((rs tb).outer.ptr, 24 * (rs tb).outer.cap.toNat) ∈ heapBlocks hs hc h rs lb := by
      simp only [heapBlocks, List.mem_append]
      tauto
    have hL : 24 * (rs tb).outer.cap.toNat < 2 ^ 64 := by
      have h' : (rs tb).outer.ptr.toNat + 24 * (rs tb).outer.cap.toNat < 2 ^ 64 := hlow _ hmem
      omega
    exact ⟨_, hmem, inRange_of_add h7 (by omega) hL⟩

end

end ProverX64V3Clmul.Execute.SegRun
