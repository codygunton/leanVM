module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.WorkerRo
public import ProverX64V3Clmul.Execute.SegRun.Launch.Names
import ProverAsm.Heavy

/-!
# `segments::run`'s dispatch (x86-64): `WorkerPre` at a segment worker's entry

- `workerPre_of`: `WorkerPre` at an entry `m` (`AtWorker`) for the segments of its RSI and RDX, from the launch's facts (`LIn`) and the bytes left unchanged
  (`ChOff`). It names no dispatch and no runtime: the claims' proof takes it at a ghost runtime's state;
- `workerRoom_of`: `WorkerRoom`, from `RoomIn`: the counts of memory and of the predicted arguments at most `cellBumps * maxSteps`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState cellBumps maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount CountsAtMost prep_args)
open ProverX64V3Clmul.Hints (GPowHdr TableMem inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions_of_segJt)
open ProverX64V3Clmul.Execute.SegRun (WorkerPre WorkerRoom workerRoom_of_le workerFrame workerReads
  workerConsts WorkerR WorkerW outBytes cellBytes pageCells cellAddr ownLowLabel)
open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.SegWalk.Kit (workerKit memEntries)
open ProverX64V3Clmul.Execute.WalkMem (pageBytes)

@[expose] public section

/-- **The counts a dispatch starts from**: memory's and the predicted arguments' at most
`cellBumps * maxSteps`, as a serial run's from count-free memory are. -/
structure RoomIn (yp : WalkState GPow) (p : Prediction Arg) : Prop where
  cells : CountsAtMost (cellBumps * maxSteps) yp.1
  args : ∀ a ∈ p.args, a.2.1.count ≤ cellBumps * maxSteps

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ σ1 : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState}
  {Ch : BitVec 64 → Prop} {S lo hi : Nat} {m : MachineData} {q : BitVec 64}
  {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
  {rt : Runtime} {P : BitVec 64 → Prop} {Lv : List Region}

/-- **`WorkerRoom`** from the counts. -/
theorem workerRoom_of (h : RoomIn yp p) (bs : List Nat) (m : MachineData) :
    WorkerRoom c.plan yp p bs m :=
  workerRoom_of_le h.cells h.args

/-! ## The regions the worker reads -/

omit [Host] in
/-- The elements of a `Vec` in a block that does not wrap do not wrap. -/
theorem vec_noWrap {d : DataMem} {a : BitVec 64} {h : VecHdr} {len size : Nat}
    (hv : VecHdrAt d a h len) (hb : ∀ b ∈ h.block size, NoWrap b.1 b.2) :
    NoWrap h.ptr (size * len) := by
  have hle := hv.2.2.2
  by_cases h0 : h.cap = 0
  · rw [h0] at hle
    have e : len = 0 := Nat.le_zero.mp hle
    have := h.ptr.isLt
    rw [e]
    unfold NoWrap
    omega
  · have h1 : NoWrap h.ptr (size * h.cap.toNat) := hb (h.ptr, size * h.cap.toNat) (by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _)
    have h2 := Nat.mul_le_mul_left size hle
    unfold NoWrap at h1 ⊢
    omega

/-- **`WorkerPre.rNoWrap`.** -/
theorem LIn.rNoWrap (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    ∀ x ∈ workerReads yp p (Pass.bs n c.threads) (launchEnv c ob r.bp) hc hd ha hpv hs yp.1.pages,
      NoWrap x.1 x.2 := by
  have lvN : ∀ b ∈ bl ++ own, NoWrap b.1 b.2 := L.keep.keep.disj.1
  have ownN : ∀ b ∈ own, NoWrap b.1 b.2 := fun b hb ↦ lvN b (List.mem_append_right _ hb)
  have raN : NoWrap c.ra 288 := L.layout.objs_noWrap _ (ra_obj c)
  have prN : ∀ b ∈ hc.block 8 ++ hd.block 8 ++ ha.block 48, NoWrap b.1 b.2 := fun b hb ↦
    ownN b (hH.predOwn b hb).1
  intro x hx
  unfold workerReads at hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact win_noWrap L.layout (a := 448) (n := 8) (by decide) (by decide)
    · exact win_noWrap L.layout (a := 1704) (n := 16) (by decide) (by decide)
    · exact win_noWrap L.layout (a := 704) (n := 8) (by decide) (by decide)
    · exact win_noWrap L.layout (a := 1024) (n := 72) (by decide) (by decide)
    · rw [bs_len]
      exact ownN _ L.bounds.1
    · exact win_noWrap L.layout (a := 328) (n := 96) (by decide) (by decide)
    · exact vec_noWrap hH.pred.cursors fun b hb ↦
        prN b (List.mem_append_left _ (List.mem_append_left _ hb))
    · exact vec_noWrap hH.pred.dcurs fun b hb ↦
        prN b (List.mem_append_left _ (List.mem_append_right _ hb))
    · exact vec_noWrap hH.args.hdr fun b hb ↦ prN b (List.mem_append_right _ hb)
    · exact win_noWrap L.layout (a := 776) (n := 24) (by decide) (by decide)
    · have h : hpv.ptr.toNat + 8 * hpv.cap.toNat ≤ 2 ^ 64 := ownN _ hH.pvBlk.1
      have hle := hH.pv.2.2.2
      show hpv.ptr.toNat + 8 * yp.1.pages ≤ 2 ^ 64
      omega
    · exact win_noWrap L.layout (a := 768) (n := 8) (by decide) (by decide)
    · show NoWrap c.ra 24
      unfold NoWrap at raN ⊢
      omega
    · exact vec_noWrap hH.run.streams fun b hb ↦
        lvN b (List.mem_append_left _ (hH.streamsBl b hb).1)
    · exact Merge.noWrap_win (off := 24) (m := 24) raN (by decide) (by decide)
    · exact L.launch.env.2.table.2.1
  · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hx0 with hx0 | hx0
    · have h := (L.launch.env.2.consts x0 hx0).1.2.1
      rwa [← argsConsts_len x0 hx0] at h
    · rw [List.mem_singleton] at hx0
      subst hx0
      exact (L.orig.segRo.2 _ low_mem).2.1

/-! ## The `Run` -/

/-- **The streams' `Vec` and block** are among what no segment writes. -/
theorem LHdrs.lread_streams (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs)
    (h : InRange c.ra 24 q ∨ InRegions (hs.block 40) q) : LRead c yp n ob pg (bl ++ own) q := by
  rcases h with h | ⟨b, hb, h⟩
  · refine .inr (.inl ?_)
    unfold InRange at h ⊢
    omega
  · obtain ⟨h1, h2⟩ := hH.streamsBl b hb
    exact .inr (.inr (.inr (.inr ⟨b, List.mem_append_left _ h1, L.bl_ne_out h1, h2, h⟩)))

/-- **`WorkerPre.countsLow`**: the counts' block is live. -/
theorem LHdrs.countsLow (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    4 * pcs < 2 ^ 63 := by
  have hle := hH.run.counts.2.2.2
  by_cases h0 : hcv.cap = 0
  · rw [h0] at hle
    have e : pcs = 0 := Nat.le_zero.mp hle
    rw [e]
    decide
  · have hb : (hcv.ptr, 4 * hcv.cap.toNat) ∈ bl := hH.countsBl _ (by
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _)
    have h := (L.sofar.apart.2.2 _ (L.sofar.live_of_lv (List.mem_append_left own hb))).2.2.2.1
    have h' : 4 * hcv.cap.toNat < 2 ^ 63 := h
    omega

/-- **`WorkerPre.countsLen`**. -/
theorem LHdrs.countsLen (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) :
    c.plan.prog.size ≤ pcs := by
  have h2 : WordAt st.data.dmem (c.ra + 24#64 + 16#64) 8 pcs := hH.run.counts.2.2.1
  rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 from add2 rfl] at h2
  exact Nat.le_of_eq (L.now.countsLen.2.symm.trans h2.2)

/-! ## The precondition -/

/-- **`WorkerPre` at a segment worker's entry**, however it is called, for the segments of its RSI
and RDX. -/
theorem workerPre_of (H : AtWorker c rt P Lv σ tb st.data.dmem Ch (segmentCount n c.threads) S σ1 m)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hC : ChOff c yp p n ob pg (bl ++ own) Ch (reg m .rsi).toNat (reg m .rdx).toNat)
    (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hLv : ∀ b ∈ r.gh.blocks r.t, b ∈ Lv)
    (hPg : ∀ i < yp.1.pages, ∀ q, InRange (pg i) pageBytes q → P q) :
    WorkerPre (workerKit (launchReads c r) (memEntries c.K)) rt S σ1 c.plan yp p
      (Pass.bs n c.threads) (launchEnv c ob r.bp) hc hd ha hpv hs hcv ent pcs pg yp.1.pages m := by
  obtain ⟨v, hv, hyp⟩ := L.launch.pass
  have hhi := H.hi
  have hag := H.agree L hC
  have hP := H.pred L hC hH
  have hV := H.pagesVec L hC hH
  have hW := L.pages_ok
  have hA := L.launch.env.2
  have mem : ∀ {i}, i < (Pass.bs n c.threads).length →
      (Pass.bs n c.threads).getD i 0 ∈ Pass.bs n c.threads := fun {i} hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  -- what the worker reads, unchanged and at the launch
  have rd : ∀ {q}, LRead c yp n ob pg (bl ++ own) q → m.dmem.get? q = st.data.dmem.get? q :=
    fun h ↦ H.lread_same L hC h
  have rdNT : ∀ {q}, LRead c yp n ob pg (bl ++ own) q → ∀ tb',
      ProverX64V3Clmul.Hints.DlogTableAt σ1 m.dmem tb' → ¬ TableMem tb' q :=
    fun h _ ht ↦ H.notTable (L.lread_at h) (.inl (hC.lread h)) (L.lread_notTable h) ht
  have strm := fun {q} h ↦ LHdrs.lread_streams (q := q) L hH h
  have hsv : VecHdrAt m.dmem c.ra hs yp.2.1.streams.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hH.run.streams fun q hq ↦ rd (strm (.inl hq))
  -- the bytes written are blocks' of the call's
  have wr : ∀ {q}, WorkerW yp p (Pass.bs n c.threads) ob (reg m .rsi).toNat (reg m .rdx).toNat pg
      yp.1.pages q → InRegions (bl ++ own) q := fun h ↦ L.write_lv hhi h
  have lvAt : ∀ {q}, InRegions (bl ++ own) q → AtLaunch c σ st.data.dmem q :=
    fun ⟨b, hb, h⟩ ↦ atLaunch_blk L.sofar hb h
  have lvGot : ∀ {q}, InRegions (bl ++ own) q → OffGot q := fun ⟨b, hb, h⟩ ↦
    (L.sofar.wOk _ (.inr ⟨b, List.mem_append_right _ hb, h⟩)).2.2.2.1
  have rdOk := launch_readsOk L.layout L.sofar L.launch.env.1 L.orig.readsGot L.now (d' := st.data.dmem) fun _ _ ↦ rfl
  have hpg := launch_pagesOk L.layout L.sofar L.now L.keep.keep.disj
    (by rw [L.pages]; exact L.pages_pos) (hpv := hpv) (by rw [L.pages]; exact hH.pv)
  rw [L.pages] at hpg
  have hEnv := (H.fr hC.fr).env L.now.env
  exact {
    rt := H.rt
    df := H.df
    align := H.align
    envReg := H.rdi
    hi := by rw [bs_len]; omega
    incr := fun i j hij hj ↦ Pass.incr hij (by rw [bs_len] at hj; omega)
    two := fun i hi ↦ Pass.two (by rw [bs_len] at hi; omega)
    env := by rw [bs_len, ← L.segs]; exact hEnv
    bounds := H.bounds L hC
    pred := hP.1
    args := hP.2
    nodup := L.keep.keep.fit.2.1
    offs := fun a ha ↦ (prep_args hv.prep a ha).1
    fits := fun i hi ↦ by
      have h := hv.start_lt _ (mem hi)
      omega
    pages := hV.1
    pageCount := rfl
    owned := fun j _ h2 k hk ↦ hv.owns_lt hyp (Nat.lt_of_lt_of_le h2 hhi) hk
    page := hV.2
    pageNoWrap := fun i hi ↦ (hW.1 i hi).2
    pagesApart := hW.2
    parLo := H.parLo L hC.fr
    streams := hsv
    stream := fun i hi ↦ ⟨(hH.run.stream i hi).agree fun k hk ↦ by
        obtain ⟨b, hb, hin⟩ := vec_elem_in hH.run.streams hi hk
        exact rd (strm (.inr ⟨b, hb, hin⟩)),
      SegWalk.Kit.entriesAt_frame (SegWalk.Kit.entriesAt_of_mem c.K (fun _ h ↦ .inl h)
        (hH.entries i hi)) hag⟩
    names := SegRun.Launch.launch_names L.keep.objs.names (fun _ h ↦ .inl h) hsv fun q hq ↦ rd (strm hq)
    counts := ProverX64V3Clmul.Hints.VecHdrAt.of_agree hH.run.counts fun q hq ↦
      rd (.inr (.inl (ProverX64V3Clmul.Hints.inRange_sub (o := 24) (M := 288) (by decide) hq)))
    countsLow := hH.countsLow L
    countsLen := hH.countsLen L
    streamsLen := L.now.streamsLen
    planWF := L.orig.planWF
    readsOk := fun q hq ↦ ⟨(rdOk q hq).1, rdNT (L.lread_shared hq)⟩
    gLive := H.gLive L hC hLv
    pagesOk := ⟨L.pages_pos, hpg.1, fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := hpg.2 q hq
      obtain ⟨k1, k2, k3⟩ := H.good q h1 (hq.elim (fun hq ↦ .inl (hC.lread (L.lread_own hH.pvBlk.1 hH.pvBlk.2 (hH.pvIn hq)))) fun ⟨i, hi, hq⟩ ↦ .inr (hPg i hi q hq))
      exact ⟨k1, k2, k3, h2, h3⟩⟩
    shared := H.shared L hC
    cells := fun j h1 h2 k hk hrd ↦ H.cells L hC h1 h2 hk hrd
    rOk := fun q hq ↦ by
      rcases hq with hq | hq | ⟨_, -, -, k, hk, -, -, hq⟩
      · exact H.good q (L.lread_at (L.lread_reads hH hq)) (.inl (hC.lread (L.lread_reads hH hq)))
      · exact H.good q (L.lread_at (L.lread_shared hq)) (.inl (hC.lread (L.lread_shared hq)))
      · obtain ⟨i, hi, hb, h⟩ := L.cell_page hk hq
        exact H.good q (lvAt ⟨_, List.mem_append_left _ hb, h⟩) (.inr (hPg i hi q h))
    rNoWrap := L.rNoWrap hH
    readsTable := fun tb' ht q hq ↦ rdNT (L.lread_reads hH hq) tb' ht
    empty := by
      have foot : ∀ k < 32, m.dmem.get? (addrOf emptyTableLabel + BitVec.ofNat 64 k) =
          st.data.dmem.get? (addrOf emptyTableLabel + BitVec.ofNat 64 k) := fun k hk ↦
        rd (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hk)))))))))))
      have w := fun i (hi : i < 3) ↦ (hA.tableWords.2 i hi).of_agree (d' := m.dmem) fun k hk ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact foot _ (by omega)
      exact ⟨hA.tableWords.1.of_agree fun k hk ↦ foot k (by omega), w 0 (by decide),
        w 1 (by decide), w 2 (by decide)⟩
    consts := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · exact ProverX64V3Clmul.Hints.BytesAt.of_agree (hA.consts x hx).2.1 fun k hk ↦
          rd (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
            (.inr ⟨x, hx, inRange_off0 hk⟩))))))))))
      · rw [List.mem_singleton] at hx
        subst hx
        refine ProverX64V3Clmul.Hints.BytesAt.of_agree L.orig.segRo.1.2.2.2.1 fun k hk ↦ ?_
        have hin : InRange (addrOf ownLowLabel) 4 (addrOf ownLowLabel + BitVec.ofNat 64 k) :=
          inRange_off0 hk
        exact (rd (.inr (.inr (.inr (.inl hin))))).trans (L.segRo ⟨_, low_mem, hin⟩).2.2
    aligned := fun x hx ↦ (hA.consts x hx).2.2
    groupPool := hA.groupPool
    wMapped := fun q hq ↦ (H.good q (lvAt (wr hq)) (.inl (hC.write hq))).1
    ownApart := fun j h1 h2 k hk hown q hq ↦ by
      obtain ⟨i, hi, -, hin⟩ := L.cell_page hk hq
      refine ⟨fun hsl ↦ L.out_not_page hi (slots_out hhi hsl) hin, fun j' h1' h2' hne ↦ ?_⟩
      rintro ⟨k', hk', hown', hq'⟩
      obtain rfl := L.cell_eq hk hk' hq hq'
      exact hne (hv.own_once (Nat.lt_of_lt_of_le h2' hhi) (Nat.lt_of_lt_of_le h2 hhi) hown' hown)
    wOk := fun q hq ↦ ⟨L.wOk hH hhi hq, (H.good q (lvAt (wr hq)) (.inl (hC.write hq))).2⟩
    wGot := fun l hl i hi hq ↦ lvGot (wr hq) l hl i hi rfl
    slotsLow := by
      have h := (L.sofar.apart.2.2 _ (L.sofar.live_of_lv
        (List.mem_append_right bl L.keep.keep.out))).2.2.2.2.2
      have h' : ob.toNat + outBytes * segmentCount n c.threads < 2 ^ 64 := h
      have h2 := Nat.mul_le_mul_left outBytes hhi
      show ob.toNat + outBytes * (reg m .rdx).toNat < 2 ^ 64
      omega
    table := H.tableOk L hC hH hhi hPg
    hints := H.hints L hC
    pools := H.pools L hC
    roOff := H.roOff L hC
    segConsts := H.segConsts L hC
    kitRo := fun _ h ↦ h
    kitGroup := fun _ h ↦ ⟨_, SegWalk.Kit.group_mem_walkConsts, h⟩
    errConsts := H.errConsts L hC
    keccakConsts := H.keccakConsts L hC
    roApart := fun x hx _ hq ↦ L.ro_apart hH hhi (L.roWalk hC x hx) hq
    jt := ⟨H.segJt L hC, fun x hx ↦
      have h := H.ro (L.roJt hC x hx)
      ⟨h.1, (L.orig.segRo.2 x (segRunRoRegions_of_segJt hx)).2.2.1,
        fun _ hq ↦ L.ro_apart hH hhi (L.roJt hC x hx) hq, h.2.1⟩⟩
    sites := H.sites L hC hH hhi }

end

#guard_axioms workerPre_of

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
