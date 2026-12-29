module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvFreeDef
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadNext
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailWalks

/-!
# The end of `merge` in `segments::run` (x86-64): `3480` to `3620`

`mergeEnd_walk`: every event replayed (`EvAt` at `3480`), the counts are made serial (`counts_walk`), the run goes to
`end` (`cend_walk`), `end`'s block is freed (`3614`), and output `j` is merged: `OutDone j`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (WalkState Mem Run)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segmentCount segMachine bounds_length segMerge putCountN
  putCount putCount_of_none)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq Frame.mono not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.WalkMem (memBytes walkFrame MemGrowHoleSpec)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)
open ProverX64V3Clmul.Execute.SegRun (runBytes slot outBytes walkResBytes OutHdrs)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)
open ProverX64V3Clmul.Execute.Ends (LSpec meets cZ cZ_eval)

section
set_option Elab.async false

sym_walk wEndFree := run code jumpTargets [3620] 3614 failS

/-- **`end`'s free** (`3614`): `nn = 0`, or `free(A)`. -/
public theorem endFree_meets : ∃ lv, run code jumpTargets [3620] 3614 failS = some lv ∧
    meets lv (freeSp (cZ (.load 0 232 8)) (.load 0 136 8) 3620) = true := ⟨_, wEndFree, by decide⟩

end

public section

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j m : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab bs : List Region} {σ σ' : RtState}
  {tb : Option GPowHdr} {st : MachineState} {d d' : DataMem} {h : VecHdr}

/-! ## The environments -/

/-- **The call and the callees' environments after the end's writes.** -/
theorem end_env (hL : Layout c) (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hv : VecHdrAt st.data.dmem c.ra h m)
    (hb : h.block 40 ⊆ bl) (hk : Kept st.data.dmem d') (hag : ∀ q, ¬ RunEndW c h m q →
      d'.get? q = st.data.dmem.get? q) :
    Sofar c σ (bl ++ own ++ ab) tb d' ∧ SiteIn c σ tb (bl ++ own ++ ab) d' ∧ RunEnv c σ tb d' ∧ ArgsEnv c σ d' ∧
      ∀ q, RoByte c q → d'.get? q = st.data.dmem.get? q := by
  have hso := hE.base.sofar
  have hW : ∀ q, RunEndW c h m q → Wable c (bl ++ own ++ ab) q := fun q ↦
    runEndW_wable' hv fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (hb hr))
  have hro : ∀ q, RoByte c q → d'.get? q = st.data.dmem.get? q := fun q hq ↦
    hag q fun hw ↦ (hso.ro_quiet hq).2.2.2 (hW q hw)
  refine ⟨hso.write hW hag hk, hE.site.write hL hso hW hag hk fun i hi ↦ hag _ (hE.endOff hv hb (.inl rfl)
      (hso.frame_hi (inRange_off (show 64 + i < 2448 by omega)))),
    hE.env.1.agree (fun q hq ↦ hk q (hE.env.1.mapped hq)) fun q hq ↦ ?_, hE.env.2.agree fun q hq ↦ hro q (argsFoot_ro hq), hro⟩
  rcases hq.ro with hq | hq | hq
  · exact hro q hq
  · exact hag q fun hw ↦ (hso.wOk q (hW q hw)).2.1 hq
  · -- the plan's pointer in the `Mem`
    obtain ⟨hnwL, hpw⟩ := hE.objs.1
    have p4 := List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1
    have h5 := p4.1
    simp only [List.pairwise_cons] at h5
    have nma : NoWrap c.ma memBytes := hnwL (c.ma, memBytes) (by simp)
    have hin : InRange c.ma memBytes q := ProverX64V3Clmul.Hints.inRange_sub (o := 728) (show 728 + 8 ≤ 768 by decide) hq
    refine hag q fun hw ↦ ?_
    rcases hw with hw | hw | ⟨x, hx, hw⟩
    · obtain ⟨x, hx, rfl⟩ := InRange.exists hq
      rw [BitVec.add_assoc, show (728#64 : BitVec 64) = BitVec.ofNat 64 728 from rfl, ← BitVec.ofNat_add] at hw
      exact off_word (o := 760) nma (show 728 + x < 768 by omega) (by decide) (.inl (by omega)) hw
    · exact KeccakGkr.not_inRange_of_apart' nma (hnwL (c.ra, runBytes) (by simp)) (h5.2.2.1 (c.ra, runBytes) (by simp))
        hin (ProverX64V3Clmul.Hints.inRange_sub (o := 276) (show 276 + 8 ≤ 288 by decide) hw)
    · obtain ⟨r, hr, hw⟩ := nextAt_in hv hx hw
      exact KeccakGkr.not_inRange_of_apart' nma
        (hnwL r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hb hr)))))
        (p4.2.2 (c.ma, memBytes) (by simp) r (hb hr)) hin hw

/-- **After `end`'s free** (`Drops`): the call, the environments, the objects and the bytes the merge asks for. -/
theorem free_env (hL : Layout c) (hK : KitImage c) (hso : Sofar c σ (bl ++ own ++ ab) tb d)
    (hsite : SiteIn c σ tb (bl ++ own ++ ab) d) (henv : RunEnv c σ tb d)
    (hargs : ArgsEnv c σ d) {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (ho : ObjsHeld c σ tb d w es bl) (hlv : ∀ b ∈ own ++ ab, b ∈ σ.live ∧ 0 < b.2)
    (hdj : Disjoint (bl ++ own ++ ab)) (hbs : ∀ b, b ∈ bs ↔ b ∈ ab) (D : Drops c [] σ d bs σ' d') :
    Sofar c σ' (bl ++ own) tb d' ∧ SiteIn c σ' tb (bl ++ own) d' ∧ RunEnv c σ' tb d' ∧ ArgsEnv c σ' d' ∧ ObjsHeld c σ' tb d' w es bl ∧
      (∀ b ∈ own, b ∈ σ'.live) ∧
      ∀ q, InRange c.R 2448 q ∨ InRegions own q ∨ RoByte c q ∨ (∃ r ∈ objRegions c, InRange r.1 r.2 q) → d'.get? q = d.get? q := by
  have hsub : ∀ b ∈ bs, b ∈ bl ++ own ++ ab := fun b hb ↦ List.mem_append_right _ ((hbs b).mp hb)
  have hpw := List.pairwise_append.mp hdj.2
  have hno : ∀ b ∈ bl ++ own, b ∉ bs := fun b hb hbb ↦ by
    have hba := (hbs b).mp hbb
    exact not_apart_self (hlv b (List.mem_append_right _ hba)).2 (hpw.2.2 b hb b hba)
  have hbl : ∀ b ∈ bl ++ own ++ ab, b ∈ σ.live := fun b hb ↦ hso.live_of_lv hb
  have F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d') :=
    D.fr.mono (fun q hq ↦ hq.elim (fun h ↦ c.call_scratch h) fun ⟨w, hw, _⟩ ↦ absurd hw List.not_mem_nil) fun _ h ↦ h
  have roOff : ∀ q, RoByte c q → ¬ InRegions bs q := fun q hq ⟨b, hb, hin⟩ ↦
    (hso.ro_quiet hq).2.2.2 (.inr ⟨b, List.mem_append_right _ (hsub b hb), hin⟩)
  have get : ∀ q, ¬ σ.own q → (d.get? q).isSome → ¬ c.callStk q → ¬ InRegions bs q → d'.get? q = d.get? q :=
    fun q h1 h2 h3 h4 ↦ D.fr.get_eq h1
      (fun h ↦ h.elim h3 fun ⟨w, hw, _⟩ ↦ absurd hw List.not_mem_nil) h4 h2
  have getRo : ∀ q, RoByte c q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hso.ro_quiet hq
    exact get q h1 h2 (fun h ↦ h3 (scratchRet_of_scratch (c.call_scratch h))) (roOff q hq)
  have hlv' : ∀ x, x ∈ bl ++ own ↔ x ∈ bl ++ own ++ ab ∧ x ∉ bs := fun x ↦ by
    constructor
    · exact fun hx ↦ ⟨List.mem_append_left _ hx, hno x hx⟩
    · rintro ⟨hx, hn⟩
      exact (List.mem_append.mp hx).resolve_right fun hx ↦ hn ((hbs x).mpr hx)
  have hso' : Sofar c σ' (bl ++ own) tb d' := hso.frees henv hsub hlv' F D.live D.hole hL
  have getFr : ∀ q, InRange c.R 2448 q → d'.get? q = d.get? q := fun q hq ↦ by
    have hst := hso.frame_stack (hso.frame_hi hq)
    exact get q (hso.rtPre.2.2.2.1 _ hst) (hso.stack_mapped hst) (hso.not_callStk hq) fun ⟨b, hb, hin⟩ ↦
      hso.frame_off (hsub b hb) hq hin
  refine ⟨hso', hsite.frees hL hso hso' hsub (fun x hx ↦ List.mem_append_left _ hx) F D.live fun i hi ↦
      getFr _ (inRange_off (show 64 + i < 2448 by omega)), henv.frees hL hso hsub (fun q hq ↦ roOff q (hK q hq)) F
      D.live, (ArgsEnv.swapOn hargs fun q hq ho' ↦ ?_).agree fun q hq ↦ getRo q (argsFoot_ro hq),
    ObjsHeld.frees hL hso henv hsub ho (fun x hx ↦ hbl x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (fun x hx ↦ hno x (List.mem_append_left _ hx)) F D.live, fun b hb ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hso.ro_quiet (argsFoot_ro (c := c) hq)
    rcases F.2.2.2.2.1 q ho' with h' | h' | h'
    · exact h1 h'
    · exact not_isNone_of_isSome h2 h'
    · exact roOff q (argsFoot_ro hq) h'
  · exact (mem_of_swap D.live b).mpr ⟨(hlv b (List.mem_append_left _ hb)).1, hno b (List.mem_append_right _ hb)⟩
  · rcases hq with hq | ⟨r, hr, hq⟩ | hq | ⟨r, hr, hq⟩
    · exact getFr q hq
    · have hrσ := (hlv r (List.mem_append_left _ hr)).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := hso.live_safe hrσ hq
      refine get q h1 h2 (fun h ↦ h3 (scratchRet_of_scratch (c.call_scratch h))) fun ⟨b, hb, hin⟩ ↦ ?_
      exact KeccakGkr.not_inRange_of_apart' (hso.apart.2.2 r hrσ).2.1 (hso.apart.2.2 b (hbl b (hsub b hb))).2.1
        (hpw.2.2 r (List.mem_append_right _ hr) b ((hbs b).mp hb)) hq hin
    · exact getRo q hq
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hso.obj_safe hL hr hq
      refine get q h1 h2 (fun h ↦ h3 (scratchRet_of_scratch (c.call_scratch h))) fun ⟨b, hb, hin⟩ ↦ ?_
      have hbσ := hbl b (hsub b hb)
      exact KeccakGkr.not_inRange_of_apart' (hL.objs_noWrap r hr)
        (hso.apart.2.2 b hbσ).2.1 (hso.objsLive r hr b hbσ) hq hin

/-! ## Output `j` merged -/

/-- **The outputs' block is none of the prediction's.** -/
theorem OutsHeld.predOff {ob : BitVec 64} {obl : Nat → List Region} {L : Nat} (hO : OutsHeld c yp own ob obl L d)
    {hc hd : VecHdr} (hP : PredAt d (c.R + 328#64) hc hd p) :
    ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L) := fun x hx e ↦ by
  obtain ⟨H, buf, hH, rfl, rfl⟩ := hO.held
  obtain ⟨n1, h1⟩ := hH.cursors
  obtain ⟨n2, h2⟩ := hH.steps
  obtain rfl := vecHdrAt_inj hP.cursors h1
  have h3 := hP.dcurs
  rw [BitVec.add_assoc, show (328#64 : BitVec 64) + 32#64 = 360#64 from rfl] at h3
  obtain rfl := vecHdrAt_inj h3 h2
  have hn := hH.nodup
  unfold Hdrs.all Hdrs.vecs at hn
  simp only [List.append_assoc, List.nil_append, List.cons_append, List.nodup_cons] at hn
  subst e
  refine hn.1 ?_
  simp only [List.mem_append, List.mem_cons] at hx ⊢
  tauto

/-- **Every count put**: the overlay's cells are the scan's full buckets. -/
theorem itemsPut_all [ObPin] {x : CountCtx} {q : CountObj} {g : Nat → BitVec 64} {A : Cut2} (hS : CountSt c x A q g st)
    (hI : ItemsPut x q.m x.items.length) {s' w : WalkState GPow} {gs : List SegOut} {g0 : SegOut}
    (h1 : RunSegs (segMachine c.plan) x.p (Pass.bs x.n c.threads) 0 x.yp (some (s', gs))) (h2 : gs[x.j]? = some g0)
    (h3 : mergeAll (segMachine c.plan) x.p (Pass.bs x.n c.threads) ((Pass.bs x.n c.threads).length - 1) 0 s'
      (gs.take x.j) = some w) :
    ∀ k ∈ (midSeg w.1 g0 (lastOf x.j gs.length)).overlayKeys,
      putCount (skipOf (midSeg w.1 g0 (lastOf x.j gs.length)) (lastOf x.j gs.length))
        (midSeg w.1 g0 (lastOf x.j gs.length)).overlay q.m k = q.m := fun k _ ↦ by
  obtain ⟨e1, e2, -⟩ := hS.tab.seg s' w gs g0 h1 h2 h3
  rw [e1, e2]
  rcases hk : x.ov k with _ | v
  · refine putCount_of_none _ _ ?_
    unfold putCountN
    rw [hk]
  · obtain ⟨y, hy, hf, rfl⟩ := hS.tab.cov k (by rw [hk]; rfl)
    refine hI y ?_
    rw [List.take_of_length_le (Nat.le_refl _)]
    exact Worker.mem_fullList hy hf

/-- **`OutDone j`** from the merge's facts at the end's memory `st0` and the bytes kept to `3620`. -/
theorem outDone_of [ObPin] (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hpE : PassE c p n yp es')
    (hnx : NextOut c j st.data.dmem) (hcb : HeadBy s) {s' w w' : WalkState GPow} {gs : List SegOut}
    {g : SegOut} {ob : BitVec 64} {obl : Nat → List Region} (hO : MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, taken (midSeg w.1 g (lastOf j gs.length)), g.2.2) st.data.dmem)
    (hmg : segMerge w g p (bnd n c.threads j) (lastOf j gs.length) = some w') {st' : MachineState}
    (hpc : st'.pc = Host.addrOf (c.k + 3620)) (hrsp : rspOf st'.data = c.R) (hdf : st'.data.df = false)
    (hso : Sofar c σ' (bl ++ own) tb st'.data.dmem) (hsite : SiteIn c σ' tb (bl ++ own) st'.data.dmem)
    (henv : RunEnv c σ' tb st'.data.dmem) (hargs : ArgsEnv c σ' st'.data.dmem)
    (hobj : ObjsHeld c σ' tb st'.data.dmem w' (c.es0 ++ es') bl) (hlive : ∀ b ∈ own, b ∈ σ'.live)
    (hfr : ∀ q, InRange c.R 2448 q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (how : ∀ q, InRegions own q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hra : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8) (hlk : WalkMem.LinksKept c.ma st.data.dmem st'.data.dmem) :
    OutDone c s t yp p n j es' bl own σ' tb st' := by
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k :=
    fun hon x hx ↦ hfr _ (inRange_off (by omega))
  have fw : ∀ {o k v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v := fun hw hon ↦ WordAt.of_agree hw (fa hon)
  have hoO : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun l hl q ⟨r, hr, hin⟩ ↦ how q ⟨r, hl hr, hin⟩
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  have hO' := hO.move (fun o k ho ↦ fa ho.1) hra hoO hkit hlk
  have hbs : (Pass.bs n c.threads).length - 1 = gs.length := by
    unfold Pass.bs
    rw [bounds_length, hO.len, Nat.add_sub_cancel]
  have hmerged : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take (j + 1)) = some w' := mergeAll_take_succ hO.merged hO.gj' (by rw [hbs]; exact hmg)
  have subD : ∀ {l : List Region}, Disjoint (l ++ ab) → Disjoint l := fun h ↦
    ⟨fun r hr ↦ h.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp h.2).1⟩
  have hP' : ∃ hc hd ha, PredAt st'.data.dmem (c.R + 328#64) hc hd p ∧
      ArgsAt st'.data.dmem (c.R + 384#64) ha p.args ∧
      hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
      WordAt st'.data.dmem (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt st'.data.dmem (c.R + 256#64) 8 hd.ptr.toNat := by
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256⟩ := hE.pred
    exact ⟨hc, hd, ha, hP.agree (fa (by decide)) (fun i hi k hk ↦ hoO _ hcs _ (vec_elem_in hP.cursors hi hk))
        (fun i hi k hk ↦ hoO _ hds _ (vec_elem_in hP.dcurs hi hk)),
      hA.agree (fa (by decide)) (fun i hi k hk ↦ hoO _ has _ (vec_elem_in hA.hdr hi hk)), hcs, hds, has,
      fw h480 (by decide), fw h256 (by decide)⟩
  refine ⟨{
    base := ⟨⟨hpc, hrsp⟩, hdf, saved_of_frame (fun hw hon _ ↦ fw hw hon) hE.base.saved, hso⟩
    pass := hE.pass
    passE := hpE
    site := hsite
    slots := hE.slots.imp fun _ h ↦ slots_of_frame (fun hw hon _ ↦ fw hw hon) h
    env := ⟨henv, hargs⟩
    fit := hE.fit
    pred := ?_
    setup := setup_of_frame (fun hw hon _ ↦ fw hw hon) hE.setup
    bounds := bounds_of_frame (fun hw hon _ ↦ fw hw hon) (fun _ hbo q hq ↦ how q ⟨_, hbo, hq⟩) hE.bounds
    model := ⟨s', gs, w', ob, obl, {
      run := hO.segs
      len := hO.len
      le := hj
      merged := hmerged
      fits := fits_of_countsBy hcb hE.pass hO.segs hmerged
      objs := hobj
      outs := fun i g1 hg1 ↦ ?_
      held := hO'.blocks.2
      own := hO'.blocks.1
      base := hO'.words.1
      stop := hO'.words.2.1
      num := hO'.words.2.2.1 }⟩
    ownLive := fun b hb ↦ ⟨hlive b hb, (hE.ownLive b (List.mem_append_left _ hb)).2⟩
    disj := subD hE.disj
    objs := ⟨subD hE.objs.1, fun i hi ↦ hso.wrs_mapped ⟨(c.R - 8#64, 2456), by simp [wrs], inRange_off0 hi⟩,
      fun i hi ↦ hso.wrs_mapped ⟨(c.ma, memBytes), by simp [wrs, memBytes], inRange_off0 hi⟩,
      fun i hi ↦ hso.wrs_mapped ⟨(c.ra, runBytes), by simp [wrs, runBytes], inRange_off0 hi⟩⟩ }, fw hO.words.2.2.2.1 (by decide), fun ob2 h24 ↦ ?_⟩
  · obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256⟩ := hP'
    refine ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, fun ob2 L2 h1 h2 ↦ ?_⟩
    obtain rfl : ob2 = ob := BitVec.eq_of_toNat_eq (h1.2.symm.trans hO'.words.1.2)
    obtain rfl : L2 = gs.length := h2.2.symm.trans hO'.words.2.2.1.2
    exact OutsHeld.predOff hO'.blocks.2.toOutsHeld hP
  · by_cases e : i = j
    · subst e
      obtain rfl : g1 = g := Option.some.inj (hg1.symm.trans hO.gj')
      dsimp only
      rw [ite_eq_left (Nat.lt_succ_self i), hO.mm]
      obtain ⟨⟨y, h1, h2, h3, -⟩, h4⟩ := hO'.out
      exact ⟨⟨y, h1, h2, h3, fun h ↦ absurd h (Nat.not_succ_le_self i)⟩, h4⟩
    · have h := hO'.others i g1 e hg1
      have e2 : (i < j + 1) = (i < j) := propext (by omega)
      dsimp only at h ⊢
      simp only [e2]
      exact ⟨h.1.imp fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.1, fun hle ↦ hy.2.2.2 (by omega)⟩, h.2⟩
  · obtain rfl : ob2 = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans hO'.words.1.2)
    exact fw (hnx ob2 hO.words.1) (by decide)

/-! ## The stage -/

/-- **The end of output `j`'s merge** (`3480` to `3620`): every event replayed, the counts made serial, the run at `end`,
`end`'s block freed: `OutDone j` (`kO`); or a stop (`hR`). -/
theorem mergeEnd_walk [ObPin] (hp : Placed code c.k) (hL : Layout c) (hK : KitImage c)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame))
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcb : HeadBy s) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {mm : Mem GPow} (h : EvAt c 3480 s t yp p n j es' bl own ab σ tb [] mm st)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g st c.rel) {R : MachineState → Prop}
    (hR : ∀ st', AllocAbort st' → R st')
    (kO : ∀ (bl' : List Region) (σ' : RtState) (tb' : Option GPowHdr) (st' : MachineState),
      OutDone c s t yp p n j es' bl' own σ' tb' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine counts_walk hp hL hK htb0 hgrow hg h hA hR fun x q g1 st1 e1 e2 e3 e4 e5 e6 e7 e8 e9 hS hI ↦ ?_
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hE := hS.ev.env
  obtain ⟨s', gs, w, g0, ob, obl, hO, -, hmg, hobj⟩ := id hS.ev.model
  -- the run at the merge's end, its steps added
  generalize ({ w.2.1 with steps := w.2.1.steps + g0.1.steps } : Run) = r0 at hmg hobj
  have hj : x.j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  have eo : x.o = slot ob x.j := BitVec.eq_of_toNat_eq (hS.h176.2.symm.trans hO.words.2.2.2.2.2)
  obtain ⟨hs, hv, hb, hnx⟩ := ObjsHeld.streams hobj
  obtain ⟨a, C⟩ := hE.endCtx hL hO.blocks.1 hj (eo ▸ hS.h176) hS.ev.aEnd hv hb
  obtain ⟨w684, w944⟩ := hS.ev.held.1
  have w548 : WordAt st1.data.dmem (slot ob x.j + 548#64) 4 (midSeg w.1 g0 (lastOf x.j gs.length)).counts := by
    obtain ⟨⟨y, hOut, -⟩, -⟩ := hO.out
    have h := hOut.seg.counts
    rw [BitVec.add_assoc] at h
    exact h
  refine cend_walk hp hL C hS.base (hS.o45.trans eo) hS.at2 hE.base.df hv hnx w684 w944
    (by rw [start_len]; exact hE.setup.2.1) (ObjsHeld.regs hobj).1 w548 fun st2 hF ↦ ?_
  -- the objects, the call and the environments at `3614`
  obtain ⟨hso1, hsite1, henv1, hargs1, hro1⟩ := end_env hL hE hv hb hF.run.kept hF.run.same
  have hdjO : Disjoint ([(c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ q.bl) := by
    obtain ⟨h1, h2⟩ := hE.objs.1
    have hsl : ([(c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ q.bl).Sublist
        ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ q.bl ++
          x.own ++ x.ab) := by
      refine List.Sublist.trans ?_ ((List.sublist_append_left _ x.own).trans (List.sublist_append_left _ x.ab))
      exact List.Sublist.append_right (((List.Sublist.refl _).cons _).cons _) _
    exact ⟨fun r hr ↦ h1 r (hsl.subset hr), h2.sublist hsl⟩
  have hso0 : Sofar c q.σ (q.bl ++ (x.own ++ x.ab)) q.tb st1.data.dmem := by
    rw [← List.append_assoc]
    exact hE.base.sofar
  have hobj1 := ObjsHeld.putEnd hso0 hdjO hobj hv hF.run.kept hF.run.same
    (r' := movedTo r0 (x.p.start (bnd x.n c.threads x.j))
      (min (x.p.start (bnd x.n c.threads x.j)).cursors.length r0.streams.size)) hF.run.max hF.run.fp hF.run.nf
    (fun i hi ↦ by
      have hi0 : i < r0.streams.size := by rwa [movedTo_size] at hi
      have h := hF.run.next i hi0
      rw [movedTo_get hi0 hi]
      by_cases hc : i < min (x.p.start (bnd x.n c.threads x.j)).cursors.length r0.streams.size
      · rw [ite_eq_left hc] at h ⊢
        exact h
      · rw [ite_eq_right hc] at h ⊢
        exact h) rfl (movedTo_size _ _ _) (fun i hi hi' ↦ by
      rw [movedTo_get hi hi']
      by_cases hc : i < min (x.p.start (bnd x.n c.threads x.j)).cursors.length r0.streams.size
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc])
  -- the model's merge
  have hmg' : segMerge w g0 x.p (bnd x.n c.threads x.j) (lastOf x.j gs.length) =
      some ({ q.m with counts := max q.m.counts (midSeg w.1 g0 (lastOf x.j gs.length)).counts },
        movedTo r0 (x.p.start (bnd x.n c.threads x.j))
          (min (x.p.start (bnd x.n c.threads x.j)).cursors.length r0.streams.size), w.2.2) := by
    rw [movedTo_all (r := r0) (S := x.p.start (bnd x.n c.threads x.j)) rfl]
    exact hmg.trans (mergeEvs_nil.trans (congrArg some
      (mergeEnd_done (itemsPut_all hS hI hO.segs hO.gj' hO.merged))))
  -- `end`'s block
  have hnd : x.ab.Nodup := (List.pairwise_append.mp hE.disj.2).2.1.imp_of_mem fun {a b} ha _ hab e ↦ by
    subst e
    exact not_apart_self (hE.ownLive a (List.mem_append_right _ ha)).2 hab
  have B := hso1.toBase rfl hF.rsp hF.df (fun y hy ↦ List.mem_append_right _ hy) hnd
  obtain ⟨a', w128, h0, h1, -⟩ := hS.ev.aEnd
  have w128' := hF.run.frame C (x := 128) w128 (by decide)
  have w224' := hF.run.frame C (x := 224) hE.setup.2.1 (by decide)
  have hd : ∀ y ∈ ([] : List Region), y ∈ x.ab := fun y hy ↦ absurd hy List.not_mem_nil
  refine free_step hp hfree B (B.droppingH (EW := Ends.NoX)) hd endFree_meets hF.pc (bs := x.ab) ?_
    fun st3 σ3 hpc3 D3 ↦ ?_
  · have e224 : (Sym.load 0 232 8).eval (Ends.denv 2456 c.R st2.data [] (Host.addrOf (c.k + 3620)).toBitVec) =
        BitVec.ofNat 64 (min x.p.at2.cursors.length x.p.dcur.length) :=
      (B.droppingH (EW := Ends.NoX)).toDropping.load_slot B hd (o := 224) (by decide) w224'
    have e128 : (Sym.load 0 136 8).eval (Ends.denv 2456 c.R st2.data [] (Host.addrOf (c.k + 3620)).toBitVec) = a' :=
      ((B.droppingH (EW := Ends.NoX)).toDropping.load_slot B hd (o := 128) (by decide) w128').trans (ofNat_toNat' a')
    have hz : min x.p.at2.cursors.length x.p.dcur.length < 2 ^ 64 := Nat.lt_trans hE.setup.1 (by decide)
    dsimp only
    rw [cZ_eval, e224]
    rcases Nat.eq_zero_or_pos (min x.p.at2.cursors.length x.p.dcur.length) with e | e
    · exact .inl ⟨decide_eq_true ((Ends.ofNat_eq_zero hz).mpr e), h0 e⟩
    · have hm := h1 e ▸ List.mem_singleton_self (a', 8 * min x.p.at2.cursors.length x.p.dcur.length)
      exact .inr ⟨decide_eq_false fun hc ↦ Nat.ne_of_gt e ((Ends.ofNat_eq_zero hz).mp hc), _, h1 e, e128, hm,
        (hE.ownLive _ (List.mem_append_right _ hm)).1⟩
  -- `3620`
  have D := drops_of_frees hso1 D3
  obtain ⟨hso3, hsite3, henv3, hargs3, hobj3, hlv3, hq3⟩ := free_env hL hK hso1 hsite1 henv1 hargs1 hobj1 hE.ownLive hE.disj
    (fun b ↦ by rw [List.nil_append]) D
  refine kO q.bl σ3 q.tb st3 (outDone_of hE hS.ev.passE hS.ev.next hcb hO hmg' hpc3 D3.rsp D3.df
    hso3 hsite3 henv3 hargs3 hobj3 hlv3 (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (linksKept_of fun y hy ↦ ?_))
  · exact (hq3 y (.inl hy)).trans (hF.run.same y (C.frOff y hy))
  · obtain ⟨r, hr, hin⟩ := id hy
    exact (hq3 y (.inr (.inl hy))).trans (hF.run.same y (hE.endOff hv hb (.inr (List.mem_append_left _ hr)) hin))
  · exact (hq3 y (.inr (.inr (.inl (hK y hy))))).trans (hro1 y (hK y hy))
  · have hin : InRange c.ra runBytes (c.ra + 40#64 + BitVec.ofNat 64 y) := inRange_off (show 40 + y < 288 by omega)
    refine (hq3 _ (.inr (.inr (.inr ⟨(c.ra, runBytes), by simp [objRegions], hin⟩)))).trans (hF.run.same _ fun hw ↦ ?_)
    rcases hw with hw | hw | ⟨k, hk, hw⟩
    · exact KeccakGkr.not_inRange_of_apart' C.nma C.nra C.mara
        (ProverX64V3Clmul.Hints.inRange_sub (o := 760) (show 760 + 4 ≤ 768 by decide) hw) hin
    · rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add] at hw
      exact off_word (o := 276) C.nra (show 40 + y < 288 by omega) (show 276 + 8 ≤ 288 by decide) (.inl (by omega)) hw
    · have hk0 := Nat.zero_lt_of_lt hk
      exact KeccakGkr.not_inRange_of_apart' C.nra (C.noWrap hk0) (C.offRa hk0) hin (C.next_in hk hw)
  · -- the links' table's words: the end writes the `Mem`'s count of steps alone
    have hin := linksW_in (a := c.ma) hy
    refine (hq3 _ (.inr (.inr (.inr ⟨(c.ma, memBytes), by simp [objRegions], hin⟩)))).trans (hF.run.same _ fun hw ↦ ?_)
    rcases hw with hw | hw | ⟨k, hk, hw⟩
    · rw [BitVec.add_assoc, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, ← BitVec.ofNat_add] at hw
      exact off_word (o := 760) C.nma (show 696 + y < 768 by omega) (show 760 + 4 ≤ 768 by decide) (.inl (by omega)) hw
    · exact KeccakGkr.not_inRange_of_apart' C.nma C.nra C.mara hin
        (ProverX64V3Clmul.Hints.inRange_sub (o := 276) (show 276 + 8 ≤ 288 by decide) hw)
    · have hk0 := Nat.zero_lt_of_lt hk
      exact KeccakGkr.not_inRange_of_apart' C.nma (C.noWrap hk0) (C.offMa hk0) hin (C.next_in hk hw)

end

#guard_axioms mergeEnd_walk

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
