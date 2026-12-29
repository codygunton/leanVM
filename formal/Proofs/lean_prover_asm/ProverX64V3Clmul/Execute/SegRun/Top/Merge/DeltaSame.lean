module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaFacts

/-!
# `merge`'s deltas in `segments::run` (x86-64): what the scan's writes keep

The deltas written so far (`DeltaWr`) lie in the block of output `j`'s overlay's table, one of the
function's (`TabF.blk`). So every region apart from that block holds what it held where the scan
started:

- `HeadB.delta_objs`: the frame, the caller's objects and the objects' blocks (the pages' `Vec`, the
  pages);
- `HeadB.delta_out`: output `j`'s own bytes;
- `HeadB.delta_tab`: the table's control bytes and each bucket's first 44 bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Over)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs memBytes)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

/-- **A region apart from the table's block is as before**; a table of no block has no delta. -/
theorem DeltaWr.agree_apart {d d' : DataMem} {ctrl : BitVec 64}
    {T : ProverAsm.Model.Segments.RawTable Over} {D : Nat → Over → Over}
    (h : DeltaWr d d' ctrl T D) (hem : T.mask = 0 → ¬ (T.ctrl 0).toNat < 0x80)
    (hnw : T.mask ≠ 0 → NoWrap (ovBase ctrl T.mask) (ovLen T.mask)) {b : BitVec 64} {k : Nat}
    (hb : NoWrap b k) (hap : T.mask ≠ 0 → Apart b k (ovBase ctrl T.mask) (ovLen T.mask)) :
    AgreeAt d d' b k := AgreeAt.of_inRange fun q hq ↦ by
  by_cases h0 : T.mask = 0
  · refine h.same q fun i hi hf ↦ ?_
    have e : i = 0 := by omega
    subst e
    exact absurd hf (hem h0)
  · exact h.off_block (hnw h0) fun hq' ↦ not_inRange_of_apart' hb (hnw h0) (hap h0) hq hq'

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d d' : DataMem} {o ctrl : BitVec 64} {T : ProverAsm.Model.Segments.RawTable Over}
  {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat} {D : Nat → Over → Over}

/-- An empty table's control byte is not a full one. -/
theorem DeltaF.empty0 (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (h0 : T.mask = 0) :
    ¬ (T.ctrl 0).toNat < 0x80 := fun hf ↦ by
  have h := F.tab.empty h0
  have hf' : (tview (·.cell) T).Full 0 := hf
  have h1 := Worker.mem_fullList (Nat.zero_le _) hf'
  rw [h] at h1
  exact absurd h1 List.not_mem_nil

/-- The table's block is one of the function's. -/
theorem DeltaF.blk (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (h0 : T.mask ≠ 0) :
    (ovBase ctrl T.mask, ovLen T.mask) ∈ own := F.tab.blk h0

/-- The table's block does not wrap. -/
theorem HeadB.tab_noWrap [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (h0 : T.mask ≠ 0) :
    NoWrap (ovBase ctrl T.mask) (ovLen T.mask) :=
  hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ (F.blk h0)))

/-- **The frame, the caller's objects and the objects' blocks** are as before. -/
theorem HeadB.delta_objs [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (hW : DeltaWr d d' ctrl T D) {y : Region}
    (hy : y ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl) : AgreeAt d d' y.1 y.2 := by
  obtain ⟨hnw, hpw⟩ := hH.objs.1
  have p3 := List.pairwise_append.mp (List.pairwise_append.mp hpw).1
  exact hW.agree_apart F.empty0 (hH.tab_noWrap F)
    (hnw _ (List.mem_append_left _ (List.mem_append_left _ hy)))
    fun h0 ↦ p3.2.2 _ hy _ (F.blk h0)

/-- **Output `j`'s bytes** are as before: the table's block is not the outputs' block. -/
theorem HeadB.delta_out [ObPin] (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (hW : DeltaWr d d' ctrl T D) :
    AgreeAt d d' o outBytes := by
  obtain ⟨ob, L, rfl, hj, hob, -, -⟩ := id (hH.out_slot h176)
  have nwO : NoWrap ob (outBytes * L) :=
    hH.objs.1.1 _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  refine hW.agree_apart F.empty0 (hH.tab_noWrap F) (noWrap_win nwO (by decide) hOw) fun h0 ↦ ?_
  have h := (hH.winTab hL h176 (a := 408) F.tab hH.strOff.2.2 h0 (x := 0) (sz := ovLen T.mask)
    (by unfold ovLen; omega) (by
      show 0 + ovLen T.mask ≤ 48 * (T.mask + 1) + T.mask + 1 + 16
      unfold ovLen; omega)).obj
  have e : ovBase ctrl T.mask + BitVec.ofNat 64 0 = ovBase ctrl T.mask := BitVec.add_zero _
  exact apart_swap (e ▸ h)

/-- **The table's control bytes and each bucket's first 44 bytes** are as before. -/
theorem HeadB.delta_tab [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (hW : DeltaWr d d' ctrl T D) :
    AgreeAt d d' ctrl (T.mask + 16) ∧ ∀ i ≤ T.mask, AgreeAt d d' (bucketAt ctrl i) 44 :=
  hW.agree (hH.tab_noWrap F) F.empty0

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
