module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `segments::run` (x86-64): its precondition across writes on its stack

The serial part's cuts hold `segments::run`'s precondition on the entry's machine with the current
memory (`SegRunPre` at `c.virt d`). The code between two calls writes its frame. `SegRunPre.onStack`:
the precondition stays when memory changes on the call's stack only, since nothing it reads is there.
`objsAt_agree`: the objects where memory agrees on their bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (not_inRange_of_apart' InRange.exists)

public section

/-- **The objects stay** (`ObjsAt`) where memory agrees on their bytes, their blocks, the shared
reads and, if the links' table is empty, its static group (`hG`, apart from the `Mem` and its pages). -/
theorem objsAt_agree {K : MemWalkKit} {d d' : DataMem} {ma ra la : BitVec 64} {x : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
    (h : WalkMem.ObjsAt K d ma ra la x es bl)
    (hD : ProverAsm.Statement.TranscriptTier.Disjoint ((ma, memBytes) :: bl))
    (hG : ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
      NoWrap ctrl 16 ∧ BytesAt d ctrl (List.replicate 16 0xFF) ∧
        (∀ r ∈ (ma, memBytes) :: bl, Apart ctrl 16 r.1 r.2) ∧
        ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q)
    (hma : ∀ q, InRange ma memBytes q → d'.get? q = d.get? q)
    (hra : ∀ q, InRange ra 288 q → d'.get? q = d.get? q)
    (hla : ∀ q, InRange la 24 q → d'.get? q = d.get? q)
    (hbl : ∀ q, InRegions bl q → d'.get? q = d.get? q)
    (hrd : ∀ q, K.reads q → d'.get? q = d.get? q) : WalkMem.ObjsAt K d' ma ra la x es bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, rfl⟩ := h
  have hin : ∀ L : List Region, (∀ r ∈ L, r ∈ hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++
      rowSetBlocks rh ++ hk.block lanesBytes) → ∀ q, InRegions L q → d'.get? q = d.get? q :=
    fun L hL q ⟨r, hr, hq⟩ ↦ hbl q ⟨r, hL r hr, hq⟩
  have hra' : ∀ o i, o + i < 288 → d'.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hra _ (ProverX64V3Clmul.Hints.inRange_off h)
  obtain ⟨w1, w2⟩ := links_words hM
  have hG' : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      (∀ r ∈ (ma, memBytes) :: (hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
        hk.block lanesBytes), Apart hm.ctrl 16 r.1 r.2) ∧
      ∀ q, InRange hm.ctrl 16 q → d'.get? q = d.get? q := fun h0 ↦ by
    rw [h0] at w2
    exact hG hm.ctrl w1 w2
  refine ⟨hm, hs, ent, hc, pcs, rh, hk, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, rfl⟩
  · refine hM.agree ⟨fun r hr ↦ hD.1 r ?_, hD.2.sublist ?_⟩
      (fun h0 ↦ ⟨(hG' h0).1, (hG' h0).2.1⟩) (fun h0 q hq ↦ (hG' h0).2.2.1 q ?_) fun q hq ↦ ?_
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (by simp [hr])
    · simp only [List.append_assoc]
      exact List.Sublist.cons_cons _ (List.sublist_append_left _ _)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · have h : q ∈ hm.blocks x.1 :=
          (hm.blocks_perm x.1).mem_iff.mpr (List.mem_append_left _ hq)
        exact List.mem_cons_of_mem _ (by simp [h])
    · rcases hq with ⟨r, hr, hq⟩ | ⟨h0, hq⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hma q hq
        · exact hin (hm.blocks x.1) (fun r hr ↦ by simp [hr]) q ⟨r, hr, hq⟩
      · exact (hG' h0).2.2.2 q hq
  · exact hR.agree (AgreeAt.of_inRange hra)
      (fun i hi j hj ↦ hin (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj))
      fun i hi j hj ↦ hin (hc.block 4) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · exact K.entries_frame d d' _ _ (hE i hi).1 hrd
  · exact (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hin (hs.block 40)
      (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))
  · exact WordAt.of_agree h240 fun i hi ↦ hra' 240 i (by omega)
  · refine hRS.agree (fun i hi ↦ hra' 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hin ((rh[j]'hj).outer.block 24) (fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange hla)
  · refine K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra' 48 i (by omega)) fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact hla q hq
    · exact hin _ (fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) q hq

variable [Host] {c : Ctx} {σ : RtState} {lv bl : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **The image's read-only data at a cut**, from `segments::run`'s precondition there. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.image
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    SegRunImage d where
  jt := h.jt
  wconsts := h.wconsts
  lookups l hl := ⟨(h.consts.1.1 l hl).1, (h.consts.1.1 l hl).2.1⟩
  frob := h.consts.1.2.1.1
  vtable := h.consts.2.1
  constsOffTable := h.consts.2.2.2
  errBytes := h.errConsts.1.1
  runRo t ht := (h.runRo.1 t ht).1
  segRo := h.segRo.1
  groupPool := h.segRo.2.2
  segPools := h.segPools.1

/-- **`segments::run`'s precondition stays when memory changes on the call's stack only**: nothing it
reads is there; `hso'` has the runtime's precondition and the pool's environment in `d'`. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.onStack (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hso : Sofar c σ lv tb d) (hso' : Sofar c σ lv tb d') (hk : Kept d d')
    (hout : ∀ q, ¬ scratchRet c.m0 (c.S + segRunFrame) q → d'.get? q = d.get? q) :
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d') := by
  -- a range apart from the stack
  have ap : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k →
      Apart a k (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) →
      ∀ q, InRange a k q → d'.get? q = d.get? q := fun hn hap q hq ↦
    hout q (not_inRange_of_apart' hap hn hso.stack_noWrap hq)
  have obj : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q :=
    fun r hr q hq ↦ hout q (hso.obj_safe hL hr hq).2
  have hma := obj (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hra := obj (c.ra, runBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))
  have hla := obj (c.la, 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hbl : ∀ q, InRegions bl q → d'.get? q = d.get? q := fun q ⟨b, hb, hq⟩ ↦
    hout q (hso.live_safe (h.live b hb).1 hq).2
  have hrd : ∀ q, c.K.reads q → d'.get? q = d.get? q := fun q hq ↦ hout q (h.readsOk q hq).2.2.1
  -- the pool's environment
  have hE := c.E.frame σ σ (c.virt d) (c.virt d') c.threads h.pool ⟨rfl, rfl⟩ fun q hq ↦
    hout q (hso.reads q hq).2.1
  have hEr : ∀ q, c.E.reads σ (c.virt d') q ↔ c.E.reads σ (c.virt d) q := fun q ↦ (hE.1 q).1
  have hEw : ∀ q, c.E.writes σ (c.virt d') q ↔ c.E.writes σ (c.virt d) q := fun q ↦ (hE.1 q).2
  -- the links' static group
  have wma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d' (c.ma + BitVec.ofNat 64 o) 8 v →
      WordAt d (c.ma + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦
    (hma _ (ProverX64V3Clmul.Hints.inRange_off (by show _ + i < 768; omega))).symm
  have grp : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat →
      WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q :=
    fun ctrl h1 h2 ↦ by
      obtain ⟨a1, -, -, -, a5⟩ := h.empty.1 ctrl h1 h2
      exact ap a1 (a5 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8)
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have eg : ∀ {rs : List Region}, EmptyGroupOk σ d c.ma rs → EmptyGroupOk σ d' c.ma rs :=
    fun he ctrl h1 h2 ↦ by
      have h1' := wma (o := 696) (by decide) h1
      have h2' := wma (o := 704) (by decide) h2
      obtain ⟨a1, a2, a3, a4, a5⟩ := he ctrl h1' h2'
      exact ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ grp ctrl h1' h2' _
        (inRange_off0 (by simpa using hi)), a3, a4, a5⟩
  -- the image's read-only data
  have hI : SegRunImage d' := h.image.of_agree hk fun q ⟨r, hr, hq⟩ ↦ by
    unfold segRunImageRegions at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact ap (h.ro r hr).2.1 (h.ro r hr).2.2.1 q hq
          · rcases List.mem_append.mp hr with hr | hr
            · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
              have hc := (h.consts.1.1 l hl).2.2
              exact ap hc.1 hc.2.1 q hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ap h.consts.1.2.2.1 h.consts.1.2.2.2.1 q hq
              · exact ap h.consts.2.2.1.1 h.consts.2.2.1.2.1 q hq
        · have hc := h.errConsts.1.2 r hr
          exact ap hc.1 hc.2.1 q hq
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        have hb := (h.runRo.1 t ht).2
        exact ap hb.2.1 hb.2.2 q hq
    · have key : ∀ {rs : List Region}, RoPlaced c.E c.S σ bl tb (c.virt d) rs → r ∈ rs →
          d'.get? q = d.get? q := fun hp hr ↦ hout q (hp.byte ⟨r, hr, hq⟩).2.1
      exact (List.mem_append.mp hr).elim (key h.segRo.2.1) (key h.segPools.2)
  have pl : ∀ {rs : List Region}, RoPlaced c.E c.S σ bl tb (c.virt d) rs →
      RoPlaced c.E c.S σ bl tb (c.virt d') rs := fun hp r hr ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hp r hr
    refine ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3, fun i hi ↦ ?_⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h4 i hi
    exact ⟨k1, k2, k3, k4, fun hw ↦ k5 ((hEw _).mp hw), fun hr ↦ k6 ((hEr _).mp hr), k7⟩
  have hdisj := h.disj
  exact {
    rt := hso'.rtPre
    df := h.df
    align := h.align
    shared := by
      obtain ⟨ph, h1, h2⟩ := h.shared
      exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 hrd, h2.of_agree fun i hi ↦
        hma _ (ProverX64V3Clmul.Hints.inRange_off (o := 728) (by show 728 + i < 768; omega))⟩
    planWF := h.planWF
    ins := h.ins
    readsOk := fun q hq ↦ ⟨hk _ (h.readsOk q hq).1, (h.readsOk q hq).2⟩
    readsGot := h.readsGot
    counts := h.counts
    cnts := h.cnts
    empty := ⟨eg h.empty.1, fun ctrl h1 h2 ↦
      h.empty.2 ctrl (wma (o := 696) (by decide) h1) (wma (o := 704) (by decide) h2)⟩
    emptyLive := eg h.emptyLive
    objs := by
      refine objsAt_agree h.objs ⟨fun r hr ↦ hdisj.1 r ?_, hdisj.2.sublist ?_⟩
        (fun ctrl h1 h2 ↦ ?_) hma hra hla hbl hrd
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_append_right _ hr
      · exact List.Sublist.cons _ (List.Sublist.cons_cons _
          (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
      · obtain ⟨a1, a2, -, -, a5⟩ := h.empty.1 ctrl h1 h2
        refine ⟨a1, a2, fun r hr ↦ a5 r ?_, grp ctrl h1 h2⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_append_right _ hr
    live := fun b hb ↦ ⟨(h.live b hb).1, fun i hi ↦ hk _ ((h.live b hb).2.1 i hi), (h.live b hb).2.2⟩
    disj := h.disj
    res := fun i hi ↦ hk _ (h.res i hi)
    jt := hI.jt
    wconsts := hI.wconsts
    roTable := h.roTable
    constsTable := h.constsTable
    ro := fun r hr ↦ ⟨fun i hi ↦ hk _ ((h.ro r hr).1 i hi), (h.ro r hr).2⟩
    objsMapped := ⟨fun i hi ↦ hk _ (h.objsMapped.1 i hi), fun i hi ↦ hk _ (h.objsMapped.2.1 i hi),
      fun i hi ↦ hk _ (h.objsMapped.2.2 i hi)⟩
    countsLen := WordAt.of_agree h.countsLen fun i hi ↦ hra _
      (ProverX64V3Clmul.Hints.inRange_off (o := 40) (by show 40 + i < 288; omega))
    streamsLen := h.streamsLen
    fpLt := h.fpLt
    pos := h.pos
    consts := ⟨⟨fun l hl ↦ ⟨(hI.lookups l hl).1, (hI.lookups l hl).2, (h.consts.1.1 l hl).2.2⟩,
      ⟨hI.frob, h.consts.1.2.1.2.1.of_rsp hk rfl, h.consts.1.2.1.2.2⟩, h.consts.1.2.2⟩,
      hI.vtable, h.consts.2.2.1, h.consts.2.2.2⟩
    table := by
      refine ⟨ProverX64V3Clmul.Hints.DlogTableAt.of_agree h.table.1 hk ?_, h.table.2⟩
      rintro q (hq | ⟨g, e, b, hb, hq⟩)
      · exact ap h.table.1.2.1 h.table.2.1 q hq
      · subst e
        exact hout q (hso.live_safe (tableBlocks_live h.table.1 b hb).1 hq).2
    wOk := h.wOk
    wGot := h.wGot
    errConsts := ⟨⟨hI.errBytes, h.errConsts.1.2⟩, h.errConsts.2⟩
    roReads := h.roReads
    noPrint := h.noPrint
    marks := h.marks
    pool := hso'.pool
    poolReads := fun q hq ↦ h.poolReads q ((hEr q).mp hq)
    poolNeeds := fun b hb hn ↦ h.poolNeeds b hb ((hE.2 b).1.mp hn)
    poolOff := ⟨fun q hq ↦ ⟨fun hw ↦ (h.poolOff.1 q hq).1 ((hEw q).mp hw),
        fun hr ↦ (h.poolOff.1 q hq).2 ((hEr q).mp hr)⟩,
      fun q hq ↦ h.poolOff.2 q (hq.imp (hEw q).mp (hEr q).mp)⟩
    stackLive := h.stackLive
    planHead := fun q hq ↦
      have ⟨h1, h2, h3, h4⟩ := h.planHead q hq
      ⟨h1, h2, hk _ h3, h4⟩
    runRo := ⟨fun t ht ↦ ⟨hI.runRo t ht, fun i hi ↦ hk _ ((h.runRo.1 t ht).2.1 i hi),
      (h.runRo.1 t ht).2.2⟩, h.runRo.2.1, fun q hq ↦
        have ⟨h1, h2, h3⟩ := h.runRo.2.2 q hq
        ⟨h1, h2, fun hw ↦ h3 ((hEw q).mp hw)⟩⟩
    segRo := ⟨hI.segRo, pl h.segRo.2.1, hI.groupPool⟩
    segPools := ⟨hI.segPools, pl h.segPools.2⟩ }

end

end ProverX64V3Clmul.Execute.SegRun.Top
