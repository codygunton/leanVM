module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWinDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaBucket

/-!
# `merge`'s counts in `segments::run` (x86-64): the overlay's table

What the counts' scan (`3480` to `3551`) reads of output `j`, its deltas set:

- `CountF`: the overlay's table as the iterator takes it (`TabF`), each full bucket's key, counts and delta, the map `ov`
  it holds, `held`'s ends in the frame, and the model's segment they are (`seg`);
- `EvAt.countF`: from the events' state; `CountF.agree`: at new memory;
- `MergeEnv.overBucket`: a bucket's window.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event Over RunSegs mergeAll segMachine inRange memCell
  putCountN)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes CellAt OverTableAt SegTables)

@[expose] public section

/-- **What the counts' scan reads**, output `j` at `o`. -/
structure CountF [Host] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow) (own : List Region)
    (d : DataMem) (o ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over) (ov : Nat → Option Over)
    (held : Nat × Nat) : Prop where
  tab : TabF c.KS.ro own d (o + 408#64) ctrl 48 (oview T)
  /-- Each full bucket's key, count, count at entry and delta. -/
  entry : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 →
    WordAt d (bucketAt ctrl i) 4 (T.key i) ∧ WordAt d (bucketAt ctrl i + 32#64) 4 (T.val i).cell.count ∧
      WordAt d (bucketAt ctrl i + 40#64) 4 (T.val i).init ∧ WordAt d (bucketAt ctrl i + 44#64) 4 (T.val i).delta
  rep : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → ov (T.key i) = some (T.val i)
  cov : ∀ k, (ov k).isSome → ∃ i ≤ T.mask, (T.ctrl i).toNat < 0x80 ∧ T.key i = k
  /-- A serial count is a `u32`. -/
  fit : ∀ k x, putCountN (inRange held) ov k = some x → x < 2 ^ 32
  lo : WordAt d (c.R + 160#64) 4 held.1
  hi : WordAt d (c.R + 36#64) 4 held.2
  /-- The model's segment `j`, its deltas set. -/
  seg : ∀ (s' w : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    (midSeg w.1 g (lastOf j gs.length)).overlay = ov ∧
      skipOf (midSeg w.1 g (lastOf j gs.length)) (lastOf j gs.length) = inRange held ∧
      ∀ k, (ov k).isSome → k ∈ (midSeg w.1 g (lastOf j gs.length)).overlayKeys

end

public section

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : List Event} {m : Mem GPow} {st : MachineState} {d d' : DataMem} {o ctrl : BitVec 64}
  {T : ProverAsm.Model.Segments.RawTable Over} {ov : Nat → Option Over} {held : Nat × Nat}

/-- **The scan's facts** from the events' state, output `j` at the frame's word `176`. -/
theorem EvAt.countF [ObPin] (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) :
    ∃ (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over) (ov : Nat → Option Over) (held : Nat × Nat),
      CountF c p n j yp own st.data.dmem o ctrl T ov held := by
  obtain ⟨s', gs, w, g, ob, obl, hO, -⟩ := id h.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have hHp := hO.out.2.1
  have hHp' : SegWalk.Kit.HeapAt SegRun.walkConsts st.data.dmem (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) g.1 (taken (midSeg w.1 g (lastOf j gs.length))) g.2.2 (obl j) := hHp
  obtain ⟨_, _, _, _, x, sh, _, _, -, hseg, hP, -, hE⟩ := hHp'
  have ea : slot ob j + 288#64 + 120#64 = slot ob j + 408#64 := by
    rw [BitVec.add_assoc]
    rfl
  have hG := hP.overGen
  have hS := hseg.overlay
  rw [ea] at hG hS
  -- the table's block is output `j`'s, so the function's
  have hblk : x.over.mask ≠ 0 → tabBlk 48 x.overCtrl x.over.mask ∈ own := fun h0 ↦
    hO.blocks.2.sub j hj ((heap_tabBlk hHp).2 _ _ hS.hdr.ptr (by
      have h1 := hS.hdr.mask
      rw [BitVec.add_assoc] at h1
      exact h1) h0)
  -- a table of one bucket is hashbrown's static one
  have hro : x.over.mask = 0 → ∀ q, InRange x.overCtrl 16 q → InRegions c.KS.ro q := fun h0 ↦ by
    have h1 : x.overCtrl ∈ SegWalk.emptyCtrls sh := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [hP.hx, ite_eq_left h0]
      exact List.mem_singleton.mpr rfl
    exact hE _ h1
  have hT := tabF_of hG hS.hdr (·.cell) hblk hro
  obtain ⟨hlo, hhi⟩ := h.held.2 s' gs g hO.segs hO.gj'
  have hkeys : ∀ k, (g.2.1.overlay k).isSome → k ∈ g.2.1.overlayKeys := by
    obtain ⟨-, -, hrun⟩ := ProverAsm.Model.Segments.runSegs_get hO.segs
    obtain ⟨_, _, hwk, -⟩ := hrun j g hO.gj'
    exact ProverAsm.Model.Segments.segWalk_overKeys hwk
  refine ⟨x.overCtrl, x.over, (midSeg w.1 g (lastOf j gs.length)).overlay, heldOf g (lastOf j gs.length), hT,
    fun i hi hf ↦ ?_, fun i hi hf ↦ rep_full hS.rep hT.shape.pow2 hi hf, fun k hk ↦ ?_, fun k x' hk ↦ ?_, hlo, hhi,
    fun s2 w2 gs2 g2 hrs2 hg2 hm2 ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hS.full i hi hf
    refine ⟨h1, ?_, h3, h4⟩
    have h5 := h2.count
    rw [BitVec.add_assoc] at h5
    exact h5
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨i, hi, hf, hki, -⟩ := rep_bucket hS.rep (gen_full hG) hv
    exact ⟨i, hi, hf, hki⟩
  · -- the count is below `2 ^ 32`
    have hfit := (hO.fits g (List.mem_of_getElem? (i := 0) (by
      rw [List.getElem?_drop, Nat.add_zero]
      exact hO.gj'))).2.2.2.1
    unfold putCountN at hk
    have hov : (midSeg w.1 g (lastOf j gs.length)).overlay k = (g.2.1.overlay k).map fun o ↦
        if inRange (heldOf g (lastOf j gs.length)) k then o
        else { o with delta := (memCell w.1 k).count - o.init } := rfl
    rw [hov] at hk
    rcases ho : g.2.1.overlay k with _ | v
    · rw [ho] at hk
      cases hk
    · rw [ho] at hk
      cases hs : inRange (heldOf g (lastOf j gs.length)) k
      · simp only [Option.map_some, hs, Bool.false_eq_true, ↓reduceIte, and_true] at hk
        split at hk
        · cases hk
          exact hfit k v ho
        · cases hk
      · simp [hs] at hk
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hO.segs.det hrs2))
    obtain rfl := Option.some.inj (hO.gj'.symm.trans hg2)
    obtain rfl := Option.some.inj (hO.merged.symm.trans hm2)
    refine ⟨rfl, rfl, fun k hk ↦ hkeys k ?_⟩
    have hov : (midSeg w.1 g (lastOf j gs.length)).overlay k = (g.2.1.overlay k).map fun o ↦
        if inRange (heldOf g (lastOf j gs.length)) k then o
        else { o with delta := (memCell w.1 k).count - o.init } := rfl
    rw [hov, Option.isSome_map] at hk
    exact hk

/-- **A full bucket's bytes are the table's block's.** -/
theorem CountF.bucket_in (F : CountF c p n j yp own d o ctrl T ov held) {i x : Nat} (hi : i ≤ T.mask)
    (hf : (T.ctrl i).toNat < 0x80) (hx : x < 48) : InRegions own (bucketAt ctrl i + BitVec.ofNat 64 x) := by
  have h0 : T.mask ≠ 0 := F.tab.mask_ne (v := 0) (List.length_pos_of_mem (Worker.mem_fullList hi hf))
  refine ⟨_, F.tab.blk h0, ?_⟩
  rw [SegWalk.bucket_base hi]
  exact inRange_off (show 48 * (T.mask - i) + x < 48 * (T.mask + 1) + T.mask + 1 + 16 by omega)

/-- **The scan's facts at new memory**, the same on the function's blocks (`ho`, output `j` in them: `hs`), the kit's
read-only data and `held`'s ends in the frame. -/
theorem CountF.agree (F : CountF c p n j yp own d o ctrl T ov held)
    (hs : ∀ q, InRange o 584 q → InRegions own q) (ho : ∀ q, InRegions own q → d'.get? q = d.get? q)
    (hr : ∀ q, InRegions c.KS.ro q → d'.get? q = d.get? q)
    (h160 : SegWalk.AgreeAt d d' (c.R + 160#64) 4) (h36 : SegWalk.AgreeAt d d' (c.R + 36#64) 4) :
    CountF c p n j yp own d' o ctrl T ov held := by
  have hW : ∀ {x : Nat} {v : Nat}, WordAt d (o + BitVec.ofNat 64 x) 8 v → x + 8 ≤ 584 →
      WordAt d' (o + BitVec.ofNat 64 x) 8 v := fun hw hx ↦ WordAt.of_agree hw fun k hk ↦
    ho _ (hs _ (inRange_off (by omega)))
  have hT := F.tab
  have e : ∀ a b : Nat, o + BitVec.ofNat 64 a + BitVec.ofNat 64 b = o + BitVec.ofNat 64 (a + b) := fun a b ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine { F with
    tab := { hT with
      ctrlW := hW (x := 408) hT.ctrlW (by decide)
      maskW := ?_
      itemsW := ?_
      bytes := fun x hx ↦ (?_ : d'.get? _ = d.get? _).trans (hT.bytes x hx) }
    entry := fun i hi hf ↦ ?_
    lo := WordAt.of_agree F.lo h160
    hi := WordAt.of_agree F.hi h36 }
  · have h := hT.maskW
    rw [show o + 408#64 + 8#64 = o + BitVec.ofNat 64 416 from e 408 8] at h ⊢
    exact hW h (by decide)
  · have h := hT.itemsW
    rw [show o + 408#64 + 24#64 = o + BitVec.ofNat 64 432 from e 408 24] at h ⊢
    exact hW h (by decide)
  · have hx' : x < T.mask + 16 := hx
    by_cases h0 : T.mask = 0
    · exact hr _ (hT.ro h0 _ (inRange_off0 (by omega)))
    · refine ho _ ⟨_, hT.blk h0, ?_⟩
      show InRange (ctrl - BitVec.ofNat 64 (48 * (T.mask + 1))) (48 * (T.mask + 1) + T.mask + 1 + 16) _
      rw [← sub_add_off ctrl (48 * (T.mask + 1)) x]
      exact inRange_off0 (by omega)
  · have hB : ∀ {x v : Nat}, WordAt d (bucketAt ctrl i + BitVec.ofNat 64 x) 4 v → x + 4 ≤ 48 →
        WordAt d' (bucketAt ctrl i + BitVec.ofNat 64 x) 4 v := fun {x v} hw hx ↦ WordAt.of_agree hw fun k hk ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ho _ (F.bucket_in hi hf (by omega))
    obtain ⟨h1, h2, h3, h4⟩ := F.entry i hi hf
    refine ⟨?_, hB (x := 32) h2 (by decide), hB (x := 40) h3 (by decide), hB (x := 44) h4 (by decide)⟩
    have h := hB (x := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

/-- **A bucket's window** of output `j`'s overlay's table, an allocated one. -/
theorem EvAt.overBucket [ObPin] (hL : Layout c) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) (F : CountF c p n j yp own st.data.dmem o ctrl T ov held)
    (h0 : T.mask ≠ 0) {x : Nat} (hx : x ≤ T.mask) : WinW c st.data.dmem o (bucketAt ctrl x) 48 := by
  obtain ⟨_, gs, _, gj, ob, obl, hO, -⟩ := id h.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have h2 := F.tab.maskW
  rw [BitVec.add_assoc] at h2
  have hb := (heap_tabBlk hO.out.2.1).2 ctrl T.mask F.tab.ctrlW h2 h0
  have hw := h.env.winBlk hL hO.blocks.1 hj (b := ctrl - BitVec.ofNat 64 (48 * (T.mask + 1)))
    (N := 48 * (T.mask + 1) + T.mask + 1 + 16) (.inr ⟨hO.blocks.2.sub j hj hb, hO.blocks.2.fresh j hj _ hb⟩)
    (x := 48 * (T.mask - x)) (sz := 48) (by decide) (by omega)
  rwa [← SegWalk.bucket_base hx] at hw

/-- **A group's window** of output `j`'s overlay's control bytes, 16-aligned. -/
theorem EvAt.overGrp [ObPin] (hL : Layout c) (hK : KitImage c) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) (F : CountF c p n j yp own st.data.dmem o ctrl T ov held)
    {G : Nat} (hG : G = 0 ∨ T.mask ≠ 0 ∧ 16 * G + 16 ≤ T.mask + 1) :
    WinOk c st.data.dmem o (ctrl + BitVec.ofNat 64 (16 * G)) 16 := by
  obtain ⟨_, gs, _, gj, ob, obl, hO, -⟩ := id h.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have h2 := F.tab.maskW
  rw [BitVec.add_assoc] at h2
  exact (h.env.overGroup hL hK hO F.tab.ctrlW h2 hG).1

/-- Output `j`'s bytes are the function's. -/
theorem EvAt.slot_own [ObPin] (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) : ∀ q, InRange o 584 q → InRegions own q := fun q hq ↦ by
  obtain ⟨_, gs, _, gj, ob, obl, hO, -⟩ := id h.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  exact ⟨_, hO.blocks.1, slot_sub hj hq⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
