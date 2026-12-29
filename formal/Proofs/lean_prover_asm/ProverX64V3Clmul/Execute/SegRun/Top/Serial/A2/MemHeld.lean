module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Env
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreBack

/-!
# `segments::run`'s part a2 (x86-64): the `Mem` where the function changes it itself

`Mem::reserve` and `GPow::extend` change the `Mem` and leave the `Run` and the steps. The state between two of them is
`segments::run`'s precondition (`SegRunPre`), so the step reads the `Mem` from it and gives it back:

- `memSplit`: the `Mem` held (`MemHeld`), its headers named, the other objects' blocks `rs` none of its own;
- `pre_virt`: a call's precondition on the `Mem` at the entry's RSP with all of the function's stack;
- `objs_split`: the objects with another `Mem`, where memory agrees on the others.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr VecHdrAt BlocksLive)
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

public section

variable [Host] {c : Ctx} {σ : RtState} {bl own : List Region} {tb : Option GPowHdr} {d d' : DataMem}
  {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

omit [Host] in
/-- **The objects, their `Mem` replaced**: `hm` its headers, `rs` the other objects' blocks. With any `Mem` `x'` held at
`d'` in the headers `hm'`, memory the same on the `Run`, the steps' `Vec`, `rs` and the shared reads, they are the
objects with that `Mem`. -/
theorem objs_split {K : MemWalkKit} {ma ra la : BitVec 64} (h : WalkMem.ObjsAt K d ma ra la x es bl) :
    ∃ (hm : MemHdrs) (rs : List Region), MemFullAt d ma hm x.1 ∧ bl = hm.blocks x.1 ++ rs ∧
      ∀ (d' : DataMem) (hm' : MemHdrs) (x' : Mem GPow), MemFullAt d' ma hm' x' →
        (∀ p, InRange ra SegRun.runBytes p → d'.get? p = d.get? p) → (∀ p, InRange la 24 p → d'.get? p = d.get? p) →
        (∀ p, InRegions rs p → d'.get? p = d.get? p) → (∀ p, K.reads p → d'.get? p = d.get? p) →
        WalkMem.ObjsAt K d' ma ra la (x', x.2) es (hm'.blocks x' ++ rs) := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbl, hF⟩ := h.objs
  obtain ⟨rs, e⟩ : ∃ rs, rs = hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes := ⟨_, rfl⟩
  refine ⟨hm, rs, hM, by rw [hbl, e]; simp only [List.append_assoc], fun d' hm' x' hM' hra hla hrs hrd ↦ ?_⟩
  have hblk : ∀ L : List Region, (∀ r ∈ L, r ∈ rs) → ∀ p, InRegions L p → d'.get? p = d.get? p :=
    fun L hLs p ⟨r, hr, hin⟩ ↦ hrs p ⟨r, hLs r hr, hin⟩
  have hra' : ∀ o i, o + i < 288 → d'.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦ hra _ (inRange_off h)
  refine ⟨hm', hs, ent, hc, pcs, rh, hk, hM', ?_, ?_, ?_, ?_, ?_, ?_, by rw [e]; simp only [List.append_assoc], hF⟩
  · -- the `Run`
    refine hR.agree (SegWalk.AgreeAt.of_inRange hra) (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
    · exact hblk (hs.block 40) (fun r hr ↦ by simp [e, hr]) _ (vec_elem_in hR.streams hi hj)
    · exact hblk (hc.block 4) (fun r hr ↦ by simp [e, hr]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨K.entries_frame d d' _ _ (hE i hi).1 hrd,
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hblk (hs.block 40)
        (fun r hr ↦ by simp [e, hr]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · exact WordAt.of_agree h240 fun i hi ↦ hra' 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra' 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hblk ((rh[j]'hj).outer.block 24) (fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs' : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [e, hrs']
  · exact SegWalk.VecHdrAt.agree hV (SegWalk.AgreeAt.of_inRange hla)
  · -- the steps
    refine K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra' 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hla p hp
    · exact hblk _ (fun r hr ↦ by
        rw [e]
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) p hp

/-- **The `Mem` at the precondition**: held in the headers `hm`; `rs` are the other objects' blocks. -/
theorem memSplit (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks x.1 ++ rs ∧ (∀ b ∈ rs, b ∉ hm.blocks x.1) ∧
      MemHeld σ d c.ma hm x.1 tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) ∧
      ∀ (d' : DataMem) (hm' : MemHdrs) (x' : Mem GPow), MemFullAt d' c.ma hm' x' →
        (∀ p, InRange c.ra SegRun.runBytes p → d'.get? p = d.get? p) →
        (∀ p, InRange c.la 24 p → d'.get? p = d.get? p) → (∀ p, InRegions rs p → d'.get? p = d.get? p) →
        (∀ p, c.K.reads p → d'.get? p = d.get? p) →
        WalkMem.ObjsAt c.K d' c.ma c.ra c.la (x', x.2) es (hm'.blocks x' ++ rs) := by
  obtain ⟨hm, rs, hM, hbl', hmv⟩ := objs_split h.objs
  -- the `Mem`'s regions among the objects'
  have hsub : ∀ r ∈ memRegions c.ma hm x.1, r ∈ [(c.res, walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)] ++ bl :=
    fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ (hbl' ▸ List.mem_append_left _ hr)
  have hW : ∀ r ∈ memRegions c.ma hm x.1, ∀ p, InRange r.1 r.2 p → WalkMem.WalkW (c.virt d) bl p := fun r hr p hp ↦
    ⟨r, hsub r hr, hp⟩
  have hpos : ∀ r ∈ memRegions c.ma hm x.1, 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · show 0 < memBytes
      decide
    · exact h.pos r (hbl' ▸ List.mem_append_left _ hr)
  have hdj : ProverAsm.Statement.TranscriptTier.Disjoint (memRegions c.ma hm x.1) := by
    have h1 := h.disj
    rw [hbl'] at h1
    refine ⟨fun r hr ↦ h1.1 r (hbl' ▸ hsub r hr), h1.2.sublist ?_⟩
    exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _
      (List.sublist_append_left _ _))))
  have off : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ p, InRange a n p → ∀ q, WalkMem.WalkW (c.virt d) bl q → q ≠ p) →
      ∀ r ∈ memRegions c.ma hm x.1, Apart a n r.1 r.2 := fun hn hq r hr ↦
    apart_of_inRange hn (hpos r hr) fun p h1 h2 ↦ hq p h1 p (hW r hr p h2) rfl
  refine ⟨hm, rs, hbl', fun b hb hbx ↦ ?_, {
    full := hM
    mapped := h.objsMapped.1
    live := fun b hb ↦ h.live b (hbl' ▸ List.mem_append_left _ hb)
    table := h.table.1
    disj := hdj
    notOwned := fun p ⟨r, hr, hp⟩ ↦ (h.wOk p (hW r hr p hp)).1
    got := fun r hr l hl i hi hp ↦ h.wGot l hl i hi (hW r hr _ hp)
    offTable := fun r hr ↦ ⟨apart_of_inRange (hpos r hr) (by decide) fun p h1 h2 ↦
        (h.wOk p (hW r hr p h1)).2.2.2.2.1 (.inl h2), fun g hg b hb ↦
      apart_of_inRange (hpos r hr) (hso.apart.2.2 b (table_live h.table.1 hg hb)).2.2.2.2.1 fun p h1 h2 ↦
        (h.wOk p (hW r hr p h1)).2.2.2.2.1 (.inr ⟨g, hg, b, hb, h2⟩)⟩
    consts := fun r hr ↦ ⟨fun l hl ↦ off (by decide) (fun p hp q hq e ↦
        (h.wOk q hq).2.2.2.2.2.2.1 l hl (e ▸ hp)) r hr,
      off (by decide) (fun p hp q hq e ↦ (h.wOk q hq).2.2.2.2.2.2.2.1 (e ▸ hp)) r hr,
      off (by decide) (fun p hp q hq e ↦ (h.wOk q hq).2.2.2.2.2.2.2.2.2.1 (e ▸ hp)) r hr⟩
    vtable := off (by decide) fun p hp q hq e ↦ (h.wOk q hq).2.2.2.2.2.2.2.2.1 (e ▸ hp)
    pos := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
    liveOff := fun b hb p h1 h2 ↦ not_inRange_both (hso.objsLive (c.ma, memBytes) (by simp [objRegions]) b hb)
      (hdj.1 _ List.mem_cons_self) (hso.apart.2.2 b hb).2.1 h2 h1
    empty := ⟨fun ctrl h1 h2 ↦ ?_, fun h0 ↦ ?_⟩ }, fun h0 ↦ ?_, hmv⟩
  · have hd := hbl' ▸ (List.pairwise_append.mp h.disj.2).2.1
    have h1 := (List.pairwise_append.mp hd).2.2 b hbx b hb
    have h2 := h.pos b (hbl' ▸ List.mem_append_right _ hb)
    unfold Apart at h1
    omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.empty.1 ctrl h1 h2
    refine ⟨a1, a2, a3, a4, fun r hr ↦ a5 r ?_⟩
    rcases List.mem_append.mp (hsub r hr) with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))
    · exact List.mem_append_right _ hr
  · obtain ⟨w1, w2⟩ := links_words hM
    exact h.empty.2 hm.ctrl w1 (h0 ▸ w2)
  · obtain ⟨w1, w2⟩ := links_words hM
    exact (h.empty.1 hm.ctrl w1 (h0 ▸ w2)).2.2.2.2 _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- **A call's precondition on the `Mem`** at the entry's RSP, with all of the function's stack. -/
theorem pre_virt (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) {hm : MemHdrs}
    (hM : MemHeld σ d c.ma hm x.1 tb)
    (hes : hm.t.mask = 0 →
      Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    MemCallPre c.rt (c.S + segRunFrame) σ c.ma hm x.1 tb (c.virt d) where
  rt := h.rt
  df := h.df
  align := h.align
  held := hM
  consts := h.consts.1
  vtable := ⟨h.consts.2.1, h.consts.2.2.1⟩
  constsOff := h.consts.2.2.2
  tableOff := h.table.2
  vtableTable := fun r hr ↦ h.constsTable r (by
    rw [List.mem_singleton.mp hr]
    simp [constRegs])
  stack := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hso.objsOff _ (by simp [objRegions])
    · exact hso.stackLive r (hM.live r hr).1
  emptyStack := hes

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
