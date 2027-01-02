module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainLoop

/-!
# The segment worker (x86-64): a `retain` loop's edge

- `rt_next`: a leaf of a loop cut at the next loop cut (`At2.next` with the loop cuts' common
  aliases, bounds and frame), given its new windows, the source's windows in a block of the
  segment's;
- `blk_live`: the seeds' table's block, when the table has items: live, not wrapping, below
  `2 ^ 63` bytes;
- `ctrlAt_of`: a window on the control bytes holds the table's (`CtrlAt`, the bit lemmas' form).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within)

public section

/-! ## The loops' walks, edge by edge -/

theorem sig_g0A : SigIs (σOf group0 headA wGroup0.S1) σG0A = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem sig_g0B : SigIs (σOf group0 headB wGroup0.S0) σG0B = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_hAbA : SigIs (σOf headA bucketA wHeadA.S0) σHB = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_hAgA : SigIs (σOf headA groupA wHeadA.S1) σHG = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_gAgA : SigIs (σOf groupA groupA wGroupA.S0) σGG = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_gAbA : SigIs (σOf groupA bucketA wGroupA.S1) σGB = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_bAhA : SigIs (σOf bucketA headA wBucketA.S1) σBH = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_bAsA : SigIs (σOf bucketA slotA wBucketA.S3) σBS = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_sAcA : SigIs (σOf slotA copyA wSlotA.S0) σSC = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_cAeA : SigIs (σOf copyA eraseA wCopyA.S0) (σE (.var 84)) = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_eAdA : SigIs (σOf eraseA delA wEraseA.S0) σED = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2

theorem sig_dAmA : SigIs (σOf delA mirA wDelA.S0) σDM = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2

theorem sig_mAhA : SigIs (σOf mirA headA wMirA.S1) σMH = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2

theorem sig_hBbB : SigIs (σOf headB bucketB wHeadB.S1) σHB = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

theorem sig_hBgB : SigIs (σOf headB groupB wHeadB.S0) σHG = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

theorem sig_gBgB : SigIs (σOf groupB groupB wGroupB.S0) σGG = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem sig_gBbB : SigIs (σOf groupB bucketB wGroupB.S1) σGB = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

theorem sig_bBhB : SigIs (σOf bucketB headB wBucketB.S1) σBH = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem sig_bBeB : SigIs (σOf bucketB eraseB wBucketB.S2) (σE bendS) = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

theorem sig_eBdB : SigIs (σOf eraseB delB wEraseB.S0) σED = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.1.2

theorem sig_dBmB : SigIs (σOf delB mirB wDelB.S0) σDM = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem sig_mBhB : SigIs (σOf mirB headB wMirB.S1) σMH = true := by
  have h := ok_retainσ; simp only [Bool.and_eq_true] at h; exact h.2

theorem edge_g0A : loopEdge group0 headA wGroup0.S1 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1

theorem edge_hAbA : loopEdge headA bucketA wHeadA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2

theorem edge_hAgA : loopEdge headA groupA wHeadA.S1 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2

theorem edge_gAgA : loopEdge groupA groupA wGroupA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

theorem edge_gAbA : loopEdge groupA bucketA wGroupA.S1 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

theorem edge_bAhA : loopEdge bucketA headA wBucketA.S1 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem edge_bAsA : loopEdge bucketA slotA wBucketA.S3 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

theorem edge_sAcA : loopEdge slotA copyA wSlotA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem edge_cAeA : loopEdge copyA eraseA wCopyA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

theorem edge_eAdA : loopEdge eraseA delA wEraseA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.1.2

theorem edge_dAmA : loopEdge delA mirA wDelA.S0 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem edge_mAhA : loopEdge mirA headA wMirA.S1 = true := by
  have h := ok_retainA; simp only [Bool.and_eq_true] at h; exact of_decide_eq_true h.2

theorem edge_g0B : loopEdge group0 headB wGroup0.S0 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1

theorem edge_hBgB : loopEdge headB groupB wHeadB.S0 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

theorem edge_hBbB : loopEdge headB bucketB wHeadB.S1 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

theorem edge_gBgB : loopEdge groupB groupB wGroupB.S0 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem edge_gBbB : loopEdge groupB bucketB wGroupB.S1 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

theorem edge_bBhB : loopEdge bucketB headB wBucketB.S1 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem edge_bBeB : loopEdge bucketB eraseB wBucketB.S2 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

theorem edge_eBdB : loopEdge eraseB delB wEraseB.S0 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.1.2

theorem edge_dBmB : loopEdge delB mirB wDelB.S0 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem edge_mBhB : loopEdge mirB headB wMirB.S1 = true := by
  have h := ok_retainB; simp only [Bool.and_eq_true] at h; exact of_decide_eq_true h.2

theorem wr_g0S0 : writesWithin wGroup0.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem wr_g0S1 : writesWithin wGroup0.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_hAS0 : writesWithin wHeadA.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_hAS1 : writesWithin wHeadA.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_gAS0 : writesWithin wGroupA.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_gAS1 : writesWithin wGroupA.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_bAS1 : writesWithin wBucketA.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_bAS3 : writesWithin wBucketA.S3 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_sAS0 : writesWithin wSlotA.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_cAS0 : writesWithin wCopyA.S0 [(17, 0, 32)] = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_eAS0 : writesWithin wEraseA.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2

theorem wr_dAS0 : writesWithin wDelA.S0 [(16, 0, 1)] = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2

theorem wr_mAS1 : writesWithin wMirA.S1 [(16, 0, 1)] = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2

theorem wr_hBS0 : writesWithin wHeadB.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2

theorem wr_hBS1 : writesWithin wHeadB.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2

theorem wr_gBS0 : writesWithin wGroupB.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2

theorem wr_gBS1 : writesWithin wGroupB.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2

theorem wr_bBS1 : writesWithin wBucketB.S1 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem wr_bBS2 : writesWithin wBucketB.S2 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

theorem wr_eBS0 : writesWithin wEraseB.S0 lim0 = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.1.2

theorem wr_dBS0 : writesWithin wDelB.S0 [(16, 0, 1)] = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem wr_mBS1 : writesWithin wMirB.S1 [(16, 0, 1)] = true := by
  have h := ok_retainLeaves.1; simp only [Bool.and_eq_true] at h; exact h.2

/-- **A window on the control bytes** at `ctrl + p` holds `t`'s bytes from `p`. -/
theorem ctrlAt_of [Kraken.Labels] {E : Env} {r p : Nat} {ctrl : BitVec 64} {T t : RawTable Nat Cell}
    {cf : Nat → UInt8} (hb : E.base r = ctrl + BitVec.ofNat 64 p) (h : BodyAt E.mem0 ctrl T cf)
    (hp : p + 16 ≤ ctrlLen T.mask) (hcf : ∀ j < 16, cf (p + j) = t.ctrl (p + j)) :
    CtrlAt E r t p := fun j hj ↦ by
  rw [hb, addr_add, ← hcf j hj]
  exact h.ctrlBytes _ (by omega)

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The seeds' table's block**, the table not empty: one of the segment's, live, not wrapping,
below `2 ^ 56` bytes (`LiveMapped`). -/
theorem blk_live {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {cb sb : List Region}
    {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl (sb ++ cb) F d) {ctrl : BitVec 64}
    {t0 : RawTable Nat Cell} (hs : SeedBlk ctrl t0 sb) (hi : t0.items ≠ 0) :
    sb = [cellTableBlock ctrl t0.mask] ∧
      cellTableBlock ctrl t0.mask ∈ sb ++ cb ∧
      NoWrap (cellTableBlock ctrl t0.mask).1 (cellTableBlock ctrl t0.mask).2 ∧
      (cellTableBlock ctrl t0.mask).2 < 2 ^ 63 := by
  have hsb : sb = [cellTableBlock ctrl t0.mask] := by
    rcases hs with ⟨-, h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 hi
    · exact h
  have hm : cellTableBlock ctrl t0.mask ∈ sb ++ cb := by rw [hsb]; simp
  have hlive := (h.rt.live _).mpr (.inl (List.mem_append_left _ hm))
  have hlm := h.rt.at'.2.1.2.2 _ hlive
  exact ⟨hsb, hm, hlm.2.1, Nat.lt_trans hlm.2.2.2.1 (by decide)⟩

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- The iterator, its ghosts unchanged. -/
theorem Iter.congr {t0 : RawTable Nat Cell} {ctrl : BitVec 64} {g g' : Nat → BitVec 64}
    {G j0 v : Nat} (h : Iter t0 ctrl g G j0 v)
    (hid : ∀ j ∈ [70, 71, 72, 75, 76, 77], g' j = g j) : Iter t0 ctrl g' G j0 v where
  j0le := h.j0le
  grp := h.grp
  more := h.more
  vis := h.vis
  bits := by rw [hid 77 (by decide)]; exact h.bits
  next := by rw [hid 75 (by decide)]; exact h.next
  base := by rw [hid 76 (by decide)]; exact h.base
  left := by rw [hid 72 (by decide)]; exact h.left
  items := by rw [hid 70 (by decide)]; exact h.items
  growth := by rw [hid 71 (by decide)]; exact h.growth

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A table with a full bucket left to visit has items. -/
theorem Iter.items_ne {t0 : RawTable Nat Cell} {ctrl : BitVec 64} {g : Nat → BitVec 64}
    {G j0 v : Nat} (h : Iter t0 ctrl g G j0 v) {m : Nat → Option Cell} (hr : t0.Rep foldHash m) :
    t0.items ≠ 0 := by
  have := h.more; rw [← items_eq hr] at this; omega

/-- The ghosts a loop cut's facts (`Rt`) read: the closures', the prediction's, the table's, the
iterator's, the pages'. -/
@[expose] def rtIdx : List Nat :=
  keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 70, 71, 72, 73, 74, 75, 76,
    77]

/-- **A loop's facts after a leaf that writes only the frame**, their ghosts unchanged. -/
theorem Rt.leaf (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {G j0 v : Nat} {cf : Nat → UInt8} {F : Nat → Cell}
    {d d' : MachineData} (h : Rt c g cc cb sb t0 G j0 v cf F d) (hid : ∀ j ∈ rtIdx, g' j = g j)
    (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) (hdf : d'.df = d.df) :
    Rt c g' cc cb sb t0 G j0 v cf F d' := by
  obtain ⟨⟨hlo, hhi, hg, hdf0, σ', bl, hmid⟩, hpg, hsp, hcurs, hseeds, hrep, hI, hbody, hpages⟩ := h
  have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hi : ∀ j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 70, 71, 72, 73, 74,
      75, 76, 77], g' j = g j := fun j hj ↦ hid j (List.mem_append_right _ hj)
  obtain ⟨-, hbm, hnw, -⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  have hmv : (retainTo t0 v).mask = t0.mask := (retainTo_rep hrep v).2.2.2
  have hbody' : BodyAt d'.dmem (g 61) (retainTo t0 v) cf := by
    refine hbody.keep (by rw [hmv]; exact hnw) ?_
    rw [hmv]
    exact same_blk he hmid h0 hbm hs
  refine ⟨⟨hlo, hhi, hg.keep hkeep, hdf.trans hdf0, σ', bl, hmid.leaf he hlo hhi hk h0 hs⟩,
    ⟨(hi 39 (by decide)).trans hpg.n, hpg.nlt, (hi 108 (by decide)).trans hpg.nf,
      (hi 109 (by decide)).trans hpg.dnf, (hi 110 (by decide)).trans hpg.fp,
      (hi 111 (by decide)).trans hpg.stride⟩,
    ⟨(hi 106 (by decide)).trans hsp.fp, (hi 107 (by decide)).trans hsp.stride⟩, ?_,
    ⟨(hi 62 (by decide)).trans hseeds.mask, (hi 63 (by decide)).trans hseeds.growth,
      (hi 64 (by decide)).trans hseeds.items, by rw [hi 61 (by decide)]; exact hseeds.blk⟩,
    hrep, by rw [hi 61 (by decide)]; exact hI.congr fun j hj ↦ hi j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega),
    by rw [hi 61 (by decide)]; exact hbody',
    fun h ↦ ⟨(hi 73 (by decide)).trans (hpages h).1, (hi 74 (by decide)).trans (hpages h).2⟩⟩
  rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
  · exact .inl ⟨hn0, (hi 41 (by decide)).trans h41, (hi 42 (by decide)).trans h42, rfl⟩
  · refine .inr ⟨hpos, by rw [hi 41 (by decide)]; exact h41,
      by rw [hi 42 (by decide)]; exact h42, by rw [hi 41 (by decide), hi 42 (by decide)], ?_⟩
    rw [hi 41 (by decide)]
    exact filled_frame he hmid (by simp) h0 hs (le_refl _) hfil

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- `inner` in loop A, but at its next group. -/
theorem inner_A (g : Nat → BitVec 64) :
    inner 11 g = (g 72).toNat * 2 ^ 80 + 7 * 2 ^ 68 ∧ inner 13 g = (g 72).toNat * 2 ^ 80 + 5 * 2 ^ 68 ∧
    inner 14 g = (g 72).toNat * 2 ^ 80 + 4 * 2 ^ 68 ∧ inner 15 g = (g 72).toNat * 2 ^ 80 + 3 * 2 ^ 68 ∧
    inner 16 g = (g 72).toNat * 2 ^ 80 + 2 * 2 ^ 68 ∧ inner 17 g = (g 72).toNat * 2 ^ 80 + 1 * 2 ^ 68 ∧
    inner 18 g = (g 72).toNat * 2 ^ 80 + 0 * 2 ^ 68 ∧
    inner 12 g = (g 72).toNat * 2 ^ 80 + 6 * 2 ^ 68 + (2 ^ 64 - (g 75).toNat) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- `inner` in loop B, but at its next group. -/
theorem inner_B (g : Nat → BitVec 64) :
    inner 19 g = (g 72).toNat * 2 ^ 80 + 5 * 2 ^ 68 ∧ inner 21 g = (g 72).toNat * 2 ^ 80 + 3 * 2 ^ 68 ∧
    inner 22 g = (g 72).toNat * 2 ^ 80 + 2 * 2 ^ 68 ∧ inner 23 g = (g 72).toNat * 2 ^ 80 + 1 * 2 ^ 68 ∧
    inner 24 g = (g 72).toNat * 2 ^ 80 + 0 * 2 ^ 68 ∧
    inner 20 g = (g 72).toNat * 2 ^ 80 + 4 * 2 ^ 68 + (2 ^ 64 - (g 75).toNat) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

section
variable {T : Type} {c : Call T} [Host] {k : Nat}

/-- **A loop leaf at the next loop cut** `B`: `At2.next` with the loop cuts' aliases (the bounds'
windows, the page pointers' `Vec`) and bound (`n`), the frame covered, the source's windows in a
block `q` of the heap. -/
theorem rt_next {A B : Cut2} {winB : List (Nat × Nat)} (hAd : A.dirty = lim0)
    (hBd : B.dirty = lim0) (hBrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ winB)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = preArgs.aliases ++ al)
    {bd : List (Sym × Nat)} (hBbd : B.bounds = (nS, 1152921504606846976) :: bd) {j j' : Nat}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S : SState} (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : loopEdge A B S = true) {cc : Nat}
    (hg : Ghosts c (gOf (σOf A B S) (A.envAt k g st.data)) cc)
    (hpg : PredG c (gOf (σOf A B S) (A.envAt k g st.data)))
    (hfr : Fresh2 c.m0 st1.data c.Out B (gOf (σOf A B S) (A.envAt k g st.data)) 16)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k (gOf (σOf A B S) (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf (σOf A B S) (A.envAt k g st.data)) st1.data).base q.2.1 +
        BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bd,
      (q.1.eval (B.envAt k (gOf (σOf A B S) (A.envAt k g st.data)) st1.data)).toNat < q.2)
    {q : Region} (hnw : NoWrap q.1 q.2)
    (hwin : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → Within b n q)
    (hheap : ∀ a, InRange q.1 q.2 a → c.fr.Heapish a)
    (hP : P' (gOf (σOf A B S) (A.envAt k g st.data)) st1.data) :
    At2 k c.m0 frameSize c.Out (heap c j') B P' (gOf (σOf A B S) (A.envAt k g st.data)) st1 := by
  unfold loopEdge at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hcv⟩ := hok
  refine hA.next hm hpc hok hfr (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (cov_blk hAd hBd hnw hwin hheap fun a h ↦ ?_) hP
  · rw [hBal, List.mem_append] at hx
    rcases hx with hx | hx
    · refine aliases_preArgs hg ?_ ?_ (fun _ ↦ rfl) x hx
      · show (B.regions _)[10]? = _
        rw [seg_regions (rs_take15 hBrs) _ (by decide)]
        rfl
      · exact regions15 hBrs _
    · exact hal x hx
  · rw [hBbd] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · show ((gOf (σOf A B S) (A.envAt k g st.data)) 39).toNat < _
      rw [hpg.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpg.nlt; omega)]
      exact hpg.nlt
    · exact hbd x hx
  · rw [← hBd]
    exact covered_all (fun _ _ ↦ rfl) hcv (by rw [hAd]; exact h)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
