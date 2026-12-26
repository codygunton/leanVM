module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.SegRun.Worker.FixupsMirror
public import ProverAsm.Runtime.FixupsTable

/-!
# The worker's heap holds its output's fixups (`SegFixupsAt`), the part that needs no reads

NOT A CLOSED WORKER LINK: `KitFixups workerKit` (`Worker/Fixups.lean`) in two steps, WorkerSite-10c2 here and
10c3 (`FixupsReads.lean`). From `HeapAt` (`SegWalk.Kit.Heap`): the run at `o` (`RunAt`), the segment at
`o + 288` (`SegAt`: the fixups' `Vec` at `+ 24`, the fixups, the overlay's `OverTableAt` at `+ 120`) and
`HeapParts` (`overGen`, the hashbrown model of the overlay's table; `rows`, the rows' chunk tables at
`o + 48 + 32 t`, whose count is the segment's `rows t`) give `SegFixupsAt` of an output at `o` for a
segment whose fixups are well formed (`SegFixOk`, the model's: owner the model line). The overlay's
control-byte mirror comes from `RawTable.Rep.mirror` (`full_and_mask`). Open, with producers: the blocks'
ends below `2 ^ 64` (`hlow`: `LiveMapped` of the runtime, `WorkerPost`'s `Handed` / the allocator).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Segment)
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Kit

@[expose] public section

/-- A word of `n` bytes is below `256 ^ n`. -/
theorem wordAt_lt' {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n := by
  rw [← h.2]
  exact wordOf_lt_pow d a n

/-- The rows' chunk tables' buffers, by table (`o + 56 + 32 t`). -/
def rowCp (rs : Nat → RowTable) : Nat → BitVec 64 := fun tb ↦ if tb < 6 then (rs tb).outer.ptr else 0

/-- The rows' chunk tables' chunk counts, by table (`o + 64 + 32 t`). -/
def rowNch (rs : Nat → RowTable) : Nat → Nat := fun tb ↦ if tb < 6 then (rs tb).chunks.length else 0

/-- **A heap's output holds its segment's fixups** (`SegFixupsAt`, with the overlay's table `x.over`, the
fixups' buffer `x.fixups.ptr`, the rows' chunk tables `rowCp`, `rowNch`), for fixups that are well formed and
a heap whose blocks end below `2 ^ 64`. -/
theorem heapParts_fixupsAt [Kraken.Labels] {d : DataMem} {o : BitVec 64} {g : Segment}
    {ks : Array KeccakState} {hs hc : VecHdr} {x : SegTables} {h : SegHdrs} {rs : Nat → RowTable}
    {lb : List Region} (hseg : SegAt d (o + 288#64) x g)
    (hP : HeapParts loopKit d o (o + 288#64) (o + 560#64) g ks x h rs lb)
    (hlow : ∀ b ∈ heapBlocks hs hc h rs lb, b.1.toNat + b.2 < 2 ^ 64) (hF : SegFixOk g) :
    ∃ fx addr, SegFixupsAt d o g x.fixups.ptr x.overCtrl x.over (rowCp rs) (rowNch rs) addr fx := by
  have hx : h.x = x := hP.hx
  -- the fixups' `Vec` words
  have e320 : o + 288#64 + 24#64 + 8#64 = o + 320#64 := by bv_omega
  have e328 : o + 288#64 + 24#64 + 16#64 = o + 328#64 := by bv_omega
  have e408 : o + 288#64 + 120#64 = o + 408#64 := by bv_omega
  have hvp : WordAt d (o + 320#64) 8 x.fixups.ptr.toNat := by
    have := hseg.fixups.2.1
    rwa [e320] at this
  have hvl : WordAt d (o + 328#64) 8 g.fixups.size := by
    have := hseg.fixups.2.2.1
    rwa [e328] at this
  -- the fixups' buffer does not wrap
  have hfl : x.fixups.ptr.toNat + 12 * g.fixups.size < 2 ^ 64 := by
    have hle := hseg.fixups.2.2.2
    by_cases hcap : x.fixups.cap = 0
    · have h0 : x.fixups.cap.toNat = 0 := by rw [hcap]; rfl
      have := x.fixups.ptr.isLt
      omega
    · have hb : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈ x.fixups.block 12 := by
        rw [VecHdr.block, ite_eq_right hcap]
        exact List.mem_singleton_self _
      have hmem : (x.fixups.ptr, 12 * x.fixups.cap.toNat) ∈
          heapBlocks hs hc h rs lb := by
        unfold heapBlocks SegHdrs.blocks
        rw [hx]
        simp only [List.mem_append, hb, true_or, or_true]
      have h' : x.fixups.ptr.toNat + 12 * x.fixups.cap.toNat < 2 ^ 64 := hlow _ hmem
      omega
  -- the overlay's table
  have hov := hseg.overlay
  rw [e408] at hov
  obtain ⟨hdr, hfull, hrep⟩ := hov
  obtain ⟨gt, -, hgm, -, hgc, -, -, mp, hrepg, -⟩ := hP.overGen
  have hword : ∀ j < x.over.mask + 16, (x.over.ctrl j).toNat < 0x80 →
      (x.over.ctrl (j &&& x.over.mask)).toNat < 0x80 := fun j hj hf ↦ by
    have hgf : gt.Full j := by
      show (gt.ctrl j).toNat < 0x80
      rw [hgc j]; exact hf
    have hm := Worker.full_and_mask hrepg (by rw [hgm]; exact hj) hgf
    have hm' : (gt.ctrl (j &&& gt.mask)).toNat < 0x80 := hm
    rw [hgm, hgc] at hm'
    exact hm'
  have htab : RawTableAt d (o + 408#64) x.overCtrl x.over := by
    refine ⟨hdr.ptr, hdr.mask, hdr.items, fun _ ↦ hdr.ctrlBytes, ?_, ?_, ?_⟩
    · intro h0 j hj
      have h1 := (hrepg.empty (by rw [hgm]; exact h0)).2.2 j (by omega)
      have h2 : x.over.ctrl j = ProverAsm.Runtime.HashTable.ctrlEmpty := (hgc j).symm.trans h1
      rw [h2]
      decide
    · intro j hj hf
      exact (hfull (j &&& x.over.mask) Nat.and_le_right (hword j hj hf)).1
    · intro j hj hf
      have hw := (hfull (j &&& x.over.mask) Nat.and_le_right (hword j hj hf)).2.2.2
      have h32 : (x.over.val (j &&& x.over.mask)).delta < 2 ^ 32 := by
        have := wordAt_lt' hw
        rwa [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at this
      rw [Nat.mod_eq_of_lt h32]
      exact hw
  -- the rows' chunk tables; the list `fx` is `list`'s, so `rfl` fixes it in the same `refine`
  refine ⟨_, fun i ↦ if hi : i < g.fixups.size then BitVec.ofNat 64
      ((((rs g.fixups[i].table).chunks[g.fixups[i].row / 2 ^ 14]?).map (fun c ↦ c.1.ptr.toNat)).getD 0 +
        rowSize g.fixups[i].table * (g.fixups[i].row % 2 ^ 14) +
        countOff g.fixups[i].table g.fixups[i].field) else 0,
    hvp, hvl, hfl, fun i hi ↦ hseg.fixup i hi, htab, hrep, fun tb htb ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ (hF i hi).2.2.2, rfl⟩
  · -- the chunks' `Vec`
    have hrt := hP.rows tb htb
    have e1 : o + BitVec.ofNat 64 (48 + 32 * tb) + 8#64 = o + BitVec.ofNat 64 (56 + 32 * tb) :=
      add_ofNat_ofNat o (by omega)
    have e2 : o + BitVec.ofNat 64 (48 + 32 * tb) + 16#64 = o + BitVec.ofNat 64 (64 + 32 * tb) :=
      add_ofNat_ofNat o (by omega)
    have w1 := hrt.outer.2.1
    have w2 := hrt.outer.2.2.1
    rw [e1] at w1
    rw [e2] at w2
    simp only [rowCp, rowNch, ite_eq_left htb]
    exact ⟨w1, w2⟩
  · -- the count a fixup names
    obtain ⟨htab', hrow, hfield, -⟩ := hF i hi
    have hrt := hP.rows g.fixups[i].table htab'
    have hcnt := hP.counts g.fixups[i].table htab'
    have hc16 : chunkRows = 16384 := rfl
    have hnch := hrt.nChunks
    rw [hcnt, hc16] at hnch
    have hj : g.fixups[i].row / 2 ^ 14 < (rs g.fixups[i].table).chunks.length := by
      rw [hnch]; omega
    have hch := hrt.chunks (g.fixups[i].row / 2 ^ 14) hj
    have hlen := hrt.lens (g.fixups[i].row / 2 ^ 14) hj
    rw [hcnt, hc16] at hlen
    have e8 : (rs g.fixups[i].table).outer.ptr + BitVec.ofNat 64 (24 * (g.fixups[i].row / 2 ^ 14)) + 8#64 =
        (rs g.fixups[i].table).outer.ptr + BitVec.ofNat 64 (24 * (g.fixups[i].row / 2 ^ 14) + 8) :=
      add_ofNat_ofNat _ rfl
    have e16 : (rs g.fixups[i].table).outer.ptr + BitVec.ofNat 64 (24 * (g.fixups[i].row / 2 ^ 14)) + 16#64 =
        (rs g.fixups[i].table).outer.ptr + BitVec.ofNat 64 (24 * (g.fixups[i].row / 2 ^ 14) + 16) :=
      add_ofNat_ofNat _ rfl
    have w8 := hch.2.1
    have w16 := hch.2.2.1
    rw [e8] at w8
    rw [e16] at w16
    simp only [rowCp, rowNch, ite_eq_left htab', dite_eq_left hi]
    refine ⟨hj, hfield, _, _, w8, w16, ?_, ?_⟩
    · rw [hlen]
      omega
    · -- `simp` evaluates `2 ^ 14`, so the index fact is stated with `16384`
      have hj' : g.fixups[i].row / 16384 < (rs g.fixups[i].table).chunks.length := hj
      simp [List.getElem?_eq_getElem hj']

/-- The same, for `HeapAt`. -/
theorem heapAt_fixupsAt [Kraken.Labels] {ro : List Region} {d : DataMem} {o : BitVec 64} {r : Run}
    {g : Segment} {ks : Array KeccakState} {bl : List Region}
    (H : HeapAt ro d o (o + 288#64) (o + 560#64) r g ks bl)
    (hlow : ∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64) (hF : SegFixOk g) :
    ∃ (hs hc : VecHdr) (x : SegTables) (h : SegHdrs) (rs : Nat → RowTable) (lb : List Region),
      bl = heapBlocks hs hc h rs lb ∧ ∃ fx addr,
      SegFixupsAt d o g x.fixups.ptr x.overCtrl x.over (rowCp rs) (rowNch rs) addr fx := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, hbl, -⟩ := H
  have hlow' : ∀ b ∈ heapBlocks hs hc h rs lb, b.1.toNat + b.2 < 2 ^ 64 := by
    rw [← hbl]; exact hlow
  exact ⟨hs, hc, x, h, rs, lb, hbl, heapParts_fixupsAt hseg hP hlow' hF⟩

end

end ProverX64V3Clmul.Execute.SegRun
