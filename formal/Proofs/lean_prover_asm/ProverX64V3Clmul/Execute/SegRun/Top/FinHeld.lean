module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinAppend
public import ProverX64V3Clmul.Execute.SegRun.Top.FinLanes
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.RowsPart
import ProverAsm.Heavy

/-!
# The steps `finish` appends are held (x86-64)

`AtFin.finHeld`: at the end of the outputs' drops the `RowSet` and the steps' `Vec` hold (`MemWalkKit.Held`) the steps before the dispatch and the
dispatch's, whose rows are `SegsCountRows`'. The blocks of both are live and distinct; one that was live where `finish` starts is one that they had there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState Plan PassRow)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow)
open ProverX64V3Clmul.Execute.SegRun (RhAligned slot)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt RowsAppended tableHdr rowSetBlocks lanesBytes)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA live_eq inRange_first lanesLen)
open ProverX64V3Clmul.Trace.Append (Tbl CallG InLive chunksOf)
open ProverX64V3Clmul.Trace.Append.Body (TabOut BufSep TabFinSep rowsE outBlk)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **What `finish` leaves held**, at the end of the outputs' drops, in memory `d'` with the runtime at `σE`, from its start with the runtime at `σ`, the
`RowSet`'s shape `rh` and the steps' `Vec` `hk`: the dispatch's rows `rows`; the `RowSet`'s shape `rh'` and the steps' `Vec` `hh`, which hold the steps `es`
and the dispatch's. -/
structure FinHeld [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (σ : RtState) (rh : List RowsHdr) (hk : VecHdr)
    (d' : DataMem) (σE : RtState) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (rows : List CountRow) (rh' : List RowsHdr)
    (hh : VecHdr) : Prop where
  segRows : SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows
  set : RowSetAt d' (c.ra + 48#64) rh'
  al : RhAligned rh'
  steps : VecHdrAt d' c.la hh (w.2.2 ++ newLanes gs).size
  stepsAl : hh = hk ∨ (hh.ptr ≠ 0 ∧ hh.ptr.toNat % 8 = 0)
  held : c.K.Held d' (c.ra + 48#64) c.la (es ++ rows.map (·.emit)) (w.2.2 ++ newLanes gs) (rowSetBlocks rh' ++ hh.block lanesBytes)
  nodup : (rowSetBlocks rh' ++ hh.block lanesBytes).Nodup
  live : ∀ b ∈ rowSetBlocks rh' ++ hh.block lanesBytes, b ∈ σE.live
  old : ∀ b ∈ rowSetBlocks rh' ++ hh.block lanesBytes, b ∈ σ.live → b ∈ rowSetBlocks rh ++ hk.block lanesBytes

end

public section

theorem block_nodup (h : VecHdr) (k : Nat) : (h.block k).Nodup := by
  unfold VecHdr.block
  split <;> simp

/-- **A finished table's blocks are distinct.** -/
theorem TabOut.nodup [Kraken.Labels] {t : Tbl} {C : CallG} {m : MachineData} {hc : VecHdr} {cp : Nat → BitVec 64} {d : DataMem}
    (h : TabOut t C m hc cp d) (hs : BufSep t C hc cp) : (outBlk t C hc cp).Nodup := by
  have hcb : 0 < t.cb := by cases t <;> decide
  unfold outBlk
  refine List.nodup_append.2 ⟨block_nodup _ _, ?_, ?_⟩
  · refine (List.nodup_range).map_on fun i hi j hj e ↦ Classical.byContradiction fun hne ↦ ?_
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have e : cp i = cp j := congrArg Prod.fst e
    have hq : InRange (cp i) t.cb (cp i) := inRange_first (b := (cp i, t.cb)) hcb
    exact h.sep i hi _ hq j hj (fun e' ↦ hne e'.symm) (e ▸ hq)
  · rintro a ha b hb rfl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, e⟩ := cap_ne ha
    have hq : InRange (cp i) t.cb (cp i) := inRange_first (b := (cp i, t.cb)) hcb
    have e1 : cp i = hc.ptr := congrArg Prod.fst e
    have e2 : t.cb = 24 * hc.cap.toNat := congrArg Prod.snd e
    exact hs i (List.mem_range.1 hi) _ hq (e1 ▸ e2 ▸ hq)

/-- Live blocks without repetition are apart. -/
theorem live_disjoint {σ : RtState} {d : DataMem} (la : LiveApart σ d) {bs : List Region} (hn : bs.Nodup) (hl : ∀ b ∈ bs, b ∈ σ.live) : Disjoint bs :=
  ⟨fun b hb ↦ (la.2.2 b (hl b hb)).2.1, apart_of_nodup la hn hl⟩

/-- A header of 192 bytes in no live block, and live blocks without repetition, are apart. -/
theorem disjoint_rows {σ : RtState} {d : DataMem} (la : LiveApart σ d) {a : BitVec 64} {bs : List Region} (hw : NoWrap a 192)
    (ha : ∀ q, InRange a 192 q → ¬ InLive σ q) (hn : bs.Nodup) (hl : ∀ b ∈ bs, b ∈ σ.live) : Disjoint ((a, 192) :: bs) := by
  refine ⟨fun b hb ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, apart_of_nodup la hn hl⟩⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact hw
    · exact (la.2.2 b (hl b hb)).2.1
  · exact apart_of_inRange (show 0 < 192 by decide) (la.2.2 b (hl b hb)).2.2.2.2.1 fun q h1 h2 ↦ ha q h1 ⟨b, hl b hb, h2⟩

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {d : DataMem} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}
  {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat} {m1 m2 d1 dS d' : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}
  {s' w : WalkState GPow} {gs : List SegOut} {es : List Emit}

section
variable (K : FinCut c P σ l0 d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd)
  (E : FinEndAt c (finG c P σ l0 d obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d')
include K E

omit K in
/-- `steps`' block's bytes from the call site's memory to the call. -/
theorem FinEndAt.steps_ret {q : BitVec 64} (hq : InRegions (hh.block 200) q) : m.dmem.get? q = dS.get? q := by
  obtain ⟨b0, hb, hin⟩ := hq
  exact E.here.cm.same _ fun hr ↦ E.here.cm.live _ (E.here.ret_stk hr) ⟨_, (E.here.cm.sm.blk _ hb).1, hin⟩

/-- **The outputs' states appended to `steps`**, at the call. -/
theorem FinEndAt.lanes (R : RanAt c yp p n es bl own σ tb d (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl fx s' gs w)
    (hv : VecHdrAt d c.la hk w.2.2.size) : WalkMem.LanesAppended d m.dmem c.la hk hh w.2.2 (newLanes gs) := by
  have e0 : (finG c P σ l0 d obl fx z).h0 = hk := hdrAt_vec K.lay.steps
  have hN : (finG c P σ l0 d obl fx z).len0 = w.2.2.size := hv.2.2.1.2
  have hB0 : BytesAt d hk.ptr (finG c P σ l0 d obl fx z).B0 := e0 ▸ E.pre.steps.bytes
  have hBl : (finG c P σ l0 d obl fx z).B0.length = 200 * w.2.2.size := hN ▸ E.pre.steps.B0len
  have hL := R.len'
  have hlane : ∀ k g, gs[k]? = some g → k < wordOf d (c.R + 16#64) 8 ∧ (finG c P σ l0 d obl fx z).nl k = g.2.2.size ∧
      ∀ j (hj : j < g.2.2.size) i (hi : i < 25),
        WordAt d ((finG c P σ l0 d obl fx z).ln k + BitVec.ofNat 64 (200 * j + 8 * i)) 8 g.2.2[j][i].toNat := fun k g hg ↦ by
    have hk' : k < wordOf d (c.R + 16#64) 8 := hL ▸ (List.getElem?_eq_some_iff.1 hg).1
    obtain ⟨-, ⟨bs, hHeap⟩, -⟩ := R.fixed k g hg
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hPt, -, -⟩ := hHeap
    obtain ⟨hl2, hlv2, -, hw, -⟩ := hPt.lanes
    have w3 := hlv2.2.1
    have w4 := hlv2.2.2.1
    rw [show slot (ptrAt d (c.R + 24#64)) k + 560#64 + 8#64 = outA (ptrAt d (c.R + 24#64)) k + 568#64 by rw [BitVec.add_assoc]; rfl] at w3
    rw [show slot (ptrAt d (c.R + 24#64)) k + 560#64 + 16#64 = outA (ptrAt d (c.R + 24#64)) k + 576#64 by rw [BitVec.add_assoc]; rfl] at w4
    have e1 : (finG c P σ l0 d obl fx z).ln k = hl2.ptr := ptrAt_eq w3
    refine ⟨hk', w4.2, fun j hj i hi ↦ ?_⟩
    rw [e1]
    exact hw j hj i hi
  refine lanesAppended_of (ln := (finG c P σ l0 d obl fx z).ln) (nl := (finG c P σ l0 d obl fx z).nl) (d1 := d1) hv hB0 hBl
    (fun k g hg ↦ (hlane k g hg).2.1) (fun k g hg ↦ (hlane k g hg).2.2) (fun k hk' t' ht ↦ ?_) ?_ ?_
  · have hq : InRange ((finG c P σ l0 d obl fx z).ln k) (200 * (finG c P σ l0 d obl fx z).nl k)
        ((finG c P σ l0 d obl fx z).ln k + BitVec.ofNat 64 t') := inRange_ofLt ht
    obtain ⟨h1, h2⟩ := E.here.pre.steps.lanes k (show k < wordOf d (c.R + 16#64) 8 from hL ▸ hk') _ hq
    exact (E.here.s1 _ h1.it).trans (E.here.after.same _ h1.toStill h2)
  · -- the header
    have hv' := E.here.cm.sm.hdr
    have ag : ∀ i < 24, m.dmem.get? (c.la + BitVec.ofNat 64 i) = dS.get? (c.la + BitVec.ofNat 64 i) := fun i hi ↦
      E.here.cm.same _ fun hr ↦ (E.here.pre.steps.svOff _ (inRange_ofLt hi)).1.stk (E.here.ret_stk hr)
    have e : ((((finG c P σ l0 d obl fx z).holed d).C σ2 m2).at d1).lenE = w.2.2.size + lanesLen (finG c P σ l0 d obl fx z).nl gs.length := by
      rw [hL, ← hN]
      rfl
    rw [← e]
    exact SegWalk.VecHdrAt.agree hv' ag
  · -- the bytes
    have hb := E.here.cm.sm.bytes
    have e : ((((finG c P σ l0 d obl fx z).holed d).C σ2 m2).at d1).BE =
        (finG c P σ l0 d obl fx z).B0 ++ Pool.FinishCall.lanesBytes d1 (finG c P σ l0 d obl fx z).ln (finG c P σ l0 d obl fx z).nl gs.length := by
      rw [hL]
      rfl
    rw [← e]
    exact fun i hi ↦ (E.steps_ret (E.here.cm.sm.inBlock hi)).trans (hb i hi)

/-- **The `RowSet`'s blocks at the end**: live, distinct, off `steps`'; one that was live is one of the `RowSet`'s or `steps`'. -/
theorem FinEndAt.newBlocks {hcA : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64}
    (f : ∀ t, TabFinSep t 6 (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) m (withHole σE d) d' (hcA t) (cp t))
    (g : ∀ t t' : Tbl, t ≠ t' → ∀ b0 ∈ outBlk t (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) (hcA t) (cp t),
      b0 ∉ outBlk t' (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) (hcA t') (cp t')) {rh' : List RowsHdr}
    (e : rowSetBlocks rh' = Tbl.all.flatMap fun t ↦ outBlk t (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) (hcA t) (cp t)) :
    (rowSetBlocks rh' ++ hh.block 200).Nodup ∧ (∀ b0 ∈ rowSetBlocks rh' ++ hh.block 200, b0 ∈ σE.live) ∧
      ∀ b0 ∈ rowSetBlocks rh' ++ hh.block 200, b0 ∈ σ.live → b0 ∈ rowSetBlocks rh ++ hk.block 200 := by
  have e0 : (finG c P σ l0 d obl fx z).h0 = hk := hdrAt_vec K.lay.steps
  have hW : ∀ q, ((finG c P σ l0 d obl fx z).holed d).cntW q → Pool.FinishCall.stk c.R (c.S + WalkMem.walkFrame) q := fun q hq ↦
    E.here.pre.frame_stk (.inr (BarFix.sub (a := c.R) (N := 2448) (k := 16) hq (by decide) (by decide)))
  rw [e]
  refine ⟨List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun t _ ↦ TabOut.nodup (f t).out (f t).bufSep, ?_⟩, block_nodup _ _, ?_⟩, fun b0 hb ↦ ?_, fun b0 hb h0 ↦ ?_⟩
  · refine List.Pairwise.imp (R := (· ≠ ·)) (fun {t t'} hne b0 h1 h2 ↦ g t t' hne b0 h1 h2) ?_
    show Tbl.all.Nodup
    decide
  · rintro a ha b0 hb rfl
    obtain ⟨t, -, ha⟩ := List.mem_flatMap.1 ha
    exact ((f t).other a ha).1 (E.here.steps_foreign hb)
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨t, -, hb⟩ := List.mem_flatMap.1 hb
      exact (f t).live b0 hb
    · exact (E.left.steps_same E.here E.fix E.cnt E.heap.hole E.ent.hole hb).1
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨t, -, hb⟩ := List.mem_flatMap.1 hb
      have h1 := E.left.out_old E.here E.lines hW (f t).toTabFin hb h0
      rcases List.mem_append.1 h1 with h1 | h1
      · exact List.mem_append_left _ (sf_blk E.pre.rows K.parts.rows h1)
      · exact List.mem_append_right _ (e0 ▸ h1)
    · exact List.mem_append_right _ (e0 ▸ E.here.steps_old E.lines hb h0)

omit E in
/-- **The `RowSet` is aligned at the end**, if it was. -/
theorem FinEndAt.aligned (al : RowsAligned d (c.ra + 48#64)) {hcA : Tbl → VecHdr} {cp : Tbl → Nat → BitVec 64}
    (f : ∀ t, TabFinSep t 6 (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) m (withHole σE d) d' (hcA t) (cp t)) :
    RhAligned (appHdrs hcA cp fun t ↦ rowsE (((finG c P σ l0 d obl fx z).holed d).callG m2 l2 σ' pp) t) := by
  have V := K.lay.vals
  intro r hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨a1, a2⟩ := al t.idx (Nat.lt_succ_of_le t.idx_le) _ _ (K.lay.tabs t)
  have o := (f t).out
  have eh : ((finG c P σ l0 d obl fx z).A.hc0 t) = (tableHdr rh t.idx).outer := V.hc0 t
  have ec : ((finG c P σ l0 d obl fx z).A.c0 t) = (tableHdr rh t.idx).chunks.length := V.c0 t
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rcases o.bufAl with h1 | h1
    · have h1 : hcA t = (finG c P σ l0 d obl fx z).A.hc0 t := h1
      show (hcA t).ptr ≠ 0 ∧ (hcA t).ptr.toNat % 8 = 0
      rw [h1, eh]
      exact a1
    · exact h1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have hi := List.mem_range.1 hi
    show (cp t i).toNat % 8 = 0
    by_cases h0 : i < (finG c P σ l0 d obl fx z).A.c0 t
    · have h1 : cp t i = (finG c P σ l0 d obl fx z).A.cp0 t i := o.old i h0
      have h2 := V.cp0 t i (ec ▸ h0)
      rw [h1]
      show ((srcOf d (c.ra + 48#64) (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl).cp0 t i).toNat % 8 = 0
      rw [h2]
      exact a2 _ (List.getElem_mem _)
    · exact (o.newAl i (Nat.not_lt.1 h0) hi).2

end

/-- **What `finish` leaves held.** -/
theorem AtFin.finHeld (h : AtFin c s t yp p n es' bl own σ tb st)
    (K : FinCut c P σ l0 st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd) (al : RowsAligned st.data.dmem (c.ra + 48#64))
    (E : FinEndAt c (finG c P σ l0 st.data.dmem obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d')
    (R : RanAt c yp p n (c.es0 ++ es') bl own σ tb st.data.dmem (ptrAt st.data.dmem (c.R + 24#64)) (wordOf st.data.dmem (c.R + 16#64) 8) obl fx s' gs w) :
    ∃ rows rh', FinHeld c yp p n (c.es0 ++ es') σ rh hk d' σE s' gs w rows rh' hh := by
  obtain ⟨hcA, cp, f, g⟩ := E.left.fin
  obtain ⟨rows, hseg, happ⟩ := h.appended K E R fun t ↦ (f t).toTabFin
  clear h
  generalize st.data.dmem = d at *
  obtain ⟨hmm, hs1, ent, hc1, pc1, rh1, hk1, -, -, -, -, hrs, hv, hHeld, -⟩ := R.objs
  obtain rfl : rh1 = rh := rowSetAt_unique hrs K.parts.rows
  obtain rfl : hk1 = hk := (WalkMem.vecHdrAt_unique hv K.lay.steps).1
  have hla := E.lanes K R hv
  obtain ⟨hnd, hlive, hold⟩ := E.newBlocks K f g (appHdrs_blocks hcA cp _)
  have e0 : (finG c P σ l0 d obl fx z).h0 = hk1 := hdrAt_vec K.lay.steps
  have hW : ∀ q, ((finG c P σ l0 d obl fx z).holed d).cntW q → Pool.FinishCall.stk c.R (c.S + WalkMem.walkFrame) q := fun q hq ↦
    E.here.pre.frame_stk (.inr (BarFix.sub (a := c.R) (N := 2448) (k := 16) hq (by decide) (by decide)))
  have laB : ∀ q, InRange c.la 24 q → d'.get? q = m.dmem.get? q := fun q hq ↦ E.left.sv_same E.here E.ent.hole hW hq
  have hhB : ∀ q, InRegions (hh.block 200) q → d'.get? q = m.dmem.get? q := fun q ⟨b0, hb, hin⟩ ↦
    (E.left.steps_same E.here E.fix E.cnt E.heap.hole E.ent.hole hb).2 q hin
  have hnw : NoWrap (c.ra + 48#64) 192 := E.pre.rows.sfNw
  -- held at the call
  have hB1 : c.K.Held m.dmem (c.ra + 48#64) c.la (c.es0 ++ es') (w.2.2 ++ newLanes gs) (rowSetBlocks rh1 ++ hh.block lanesBytes) :=
    c.K.held_lanes_append _ _ _ _ _ _ _ _ hk1 hh hHeld hla (fun i hi ↦ E.rows_byte (inRange_ofLt hi)) fun q hq ↦ E.run_byte K hq
  refine ⟨rows, _,
    { segRows := hseg
      set := happ.choose_spec.2.1
      al := FinEndAt.aligned K al f
      steps := SegWalk.VecHdrAt.agree hla.2.1 fun i hi ↦ laB _ (inRange_ofLt hi)
      stepsAl := e0 ▸ E.stepsAl
      held := c.K.held_append _ _ _ _ _ _ _ _ _ _ hB1 happ
        (disjoint_rows K.lay.la hnw (fun q hq ↦ K.obj_live (FinCut.ra_obj c) (FinCut.rows_ra hq)) (List.nodup_append.1 K.lay.blNodup).1
          fun b0 hb ↦ K.lay.live_bl (K.lay.blMem b0 (List.mem_append_left _ hb)))
        (disjoint_rows E.rt.2.1 hnw (fun q hq ↦ (E.finLeft.hdrs q (.inr (.inr hq))).2.2) (List.nodup_append.1 hnd).1
          fun b0 hb ↦ hlive b0 (List.mem_append_left _ hb))
        fun q hq ↦ hq.elim (laB q) (hhB q)
      nodup := hnd
      live := hlive
      old := hold }⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinEndAt.lanes
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinEndAt.newBlocks
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finHeld
