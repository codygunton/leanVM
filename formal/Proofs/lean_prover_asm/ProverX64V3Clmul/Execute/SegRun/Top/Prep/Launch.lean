module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StopSpecs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.GoPool
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Objs
public import ProverX64V3Clmul.Execute.SegRun.Launch.SegJt

/-!
# `segments::run`'s dispatch's preparation (x86-64): `Ready` to `Launch`

- `launch_perm`: the call's blocks regrouped: the taken table's blocks go to the
  function's own, the new table's to the objects';
- `launch_wenv`, `launch_parLo`: the closure's environment and `par_lo`, from `cLaunch`'s words;
- `LaunchFacts`: what the launch gives beside `Launch`, for the segment worker's precondition and
  the merge's facts;
- `launch_of`: `Launch` and `LaunchFacts` at `cLaunch`;
- `ready_launch`: **part (b)**: from `Ready` the run stops or reaches `Launch`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt gpowNewFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (ownFrame ParLoAt WorkerEnvAt PredAt ArgsAt)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt)

@[expose] public section

/-- **What the launch gives beside `Launch`**, from `r` (`Ready`'s facts): the taken table's blocks
`gh` the function's; the outputs' block `ob` none of the blocks live at `Ready`; the pages' pointers
copied to `pp`; `par_lo`; RBX and the outputs' `Vec`; the objects held with the placeholder
table, their pages at `pg`. -/
structure LaunchFacts [Host] (c : Ctx) (r : Fx) (yp : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (ob : BitVec 64) (pg : Nat → BitVec 64)
    (bl own : List Region) (σ : RtState) (m : MachineData) : Prop where
  go : Go c r.σ r.d σ m.dmem
  table : GPowAt m.dmem (c.R + 1744#64) r.gh r.t
  tableOwn : ∀ b ∈ r.gh.blocks r.t, b ∈ own
  out : (ob, 584 * r.segs) ∈ own
  outNew : (ob, 584 * r.segs) ∉ r.σ.live
  /-- The pages' copy is apart from the outputs. -/
  outCopy : ∀ pp : BitVec 64, WordAt m.dmem (c.R + 784#64) 8 pp.toNat → ∀ b ∈ pagesBlk r.pages pp,
    Apart ob (584 * r.segs) b.1 b.2
  /-- The segment workers' pools off `TABLE`, from `Ready`'s precondition. -/
  poolsTable : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ ProverX64V3Clmul.Hints.TableMem r.tb q
  outVec : WordAt m.dmem (c.R + 528#64) 8 r.segs ∧ WordAt m.dmem (c.R + 536#64) 8 ob.toNat
  rbx : reg m .rbx = BitVec.ofNat 64 (584 * r.segs)
  parLo : ParLoAt m.dmem (c.R + 768#64) (parLo32 r.ow)
  env : WorkerEnvAt m.dmem (launchEnv c ob r.bp) (r.segs + 1)
  objs : ObjsHeld c σ r.tb m.dmem yp es bl
  /-- The page table: its pointer kept, page `i` at `pg i`, there and in the copy. -/
  pt : WordAt m.dmem (c.ma + 8#64) 8 r.pt.toNat ∧
    ∀ i < r.pages, WordAt m.dmem (r.pt + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  copy : ∃ pp : BitVec 64, WordAt m.dmem (c.R + 776#64) 8 r.pages ∧
    WordAt m.dmem (c.R + 784#64) 8 pp.toNat ∧ WordAt m.dmem (c.R + 792#64) 8 r.pages ∧
    (∀ b ∈ pagesBlk r.pages pp, b ∈ own ∧ (∀ x ∈ r.gh.blocks r.t, Apart b.1 b.2 x.1 x.2) ∧
      ∀ q, InRange b.1 b.2 q → ¬ c.K.reads q) ∧
    ∀ i < r.pages, WordAt m.dmem (pp + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  /-- The pages: blocks of the objects', none of the plan's shared reads. -/
  pgs : ∀ i < r.pages, (pg i, WalkMem.pageBytes) ∈ bl ∧
    ∀ q, InRange (pg i) WalkMem.pageBytes q → ¬ c.K.reads q
  mem : ∃ (h : VecHdr) (ctrl : BitVec 64) (tt : ProverAsm.Model.Segments.RawTable (List Nat)),
    MemAt m.dmem c.ma h pg ctrl tt yp.1
  /-- The pool's state, which the dispatch starts from. -/
  pool : PoolAt c σ r.tb (bl ++ own) m.dmem

/-- **The function's own blocks at the launch**, from `Ready`'s `own`: the outputs' block at `ob`, the
pages' copy at `pp`, the taken g-power table's (the `Mem`'s headers `hm` at `Ready`), then `own`. -/
def launchOwn (hm : MemHdrs) (yp : WalkState GPow) (n threads : Nat) (ob pp : BitVec 64)
    (own : List Region) : List Region :=
  [(ob, 584 * segmentCount n threads)] ++ (pagesBlk yp.1.pages pp ++ (hm.gh.blocks yp.1.g ++ own))

end

public section

/-! ## The blocks regrouped -/

/-- **The call's blocks at the launch**: the outputs' `O`, the new table's `N`, the pages' copy `P`,
`Ready`'s objects' `X ++ (G ++ T)` (`G` the taken table's) and the function's own `W`, as the
objects' and the function's. -/
theorem launch_perm (O N P X G T W : List Region) :
    List.Perm (O ++ (N ++ P) ++ (X ++ (G ++ T) ++ W)) (X ++ (N ++ T) ++ (O ++ (P ++ (G ++ W)))) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} {g : Nat → BitVec 64}
  {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

/-! ## `cLaunch`'s words -/

/-- A word of the frame at `cLaunch`. -/
theorem launch_word (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cLaunch P g st c.rel) {o : Nat}
    {v : Sym} (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ parW ++ pagesW ++ capW ++ envW) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval (cLaunch.envAt c.k g st.data)).toNat :=
  wordAt_frame (sc_at hA (pc_sc _ _ _ _)).2 fun _ hj ↦
    sc_known hA (List.mem_append_right _ (List.mem_append_right _ hw)) hj

/-- A pointer into a base region at `cLaunch`. -/
theorem launch_ptr (hg : PG c r g) {i : Nat} {b : BitVec 64} {n : Nat}
    (hb : (baseRegions c)[i]? = some (b, n)) (o : Nat) :
    (Sym.ptr i (o : Int)).eval (cLaunch.envAt c.k g st.data) = b + BitVec.ofNat 64 o := by
  refine eval_ptr (sz := n) ?_ o
  have hi : i < (baseRegions c).length := (List.getElem?_eq_some_iff.mp hb).1
  have e : cLaunch.regions g = baseRegions c ++ [(g 45, 8)] := pc_regions hg.base _ _ _ _
  show (cLaunch.regions g)[i]? = _
  rw [e, List.getElem?_append_left hi]
  exact hb

/-- **The closure's environment at `cLaunch`** (`launchEnv`): the outputs at ghost `58`. -/
theorem launch_wenv (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cLaunch P g st c.rel)
    (hg : PG c r g) (hsegs : r.segs + 1 < 2 ^ 64) :
    WorkerEnvAt st.data.dmem (launchEnv c (g 58) r.bp) (r.segs + 1) := by
  have w : ∀ {o : Nat} {v : Sym} {x : BitVec 64},
      (⟨0, o + 8, 8, v⟩ : Write) ∈ parW ++ pagesW ++ capW ++ envW →
      v.eval (cLaunch.envAt c.k g st.data) = x →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 x.toNat := fun hw e ↦
    e ▸ launch_word hA hw
  have fr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (cLaunch.envAt c.k g st.data) =
      c.R + BitVec.ofNat 64 o := fun o ↦
    (launch_ptr hg (i := 0) (b := c.R - 8#64) (n := 2456) rfl (o + 8)).trans (Merge.frame_add c o)
  have p0 : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, (baseRegions c)[i]? = some (b, n) →
      (Sym.ptr i ((0 : Nat) : Int)).eval (cLaunch.envAt c.k g st.data) = b := fun h ↦
    (launch_ptr hg h 0).trans (BitVec.add_zero _)
  have mc8 : c.R + 1704#64 + 8#64 = c.R + 1712#64 := by rw [BitVec.add_assoc]; rfl
  have dc : ∀ k : Nat, c.R + 1024#64 + BitVec.ofNat 64 k = c.R + BitVec.ofNat 64 (1024 + k) :=
    fun k ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlen : (g 48).toNat = r.segs + 1 := by
    rw [hg.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsegs]
  exact {
    env := w (o := 448) (v := .ptr 0 1712) (by decide) (fr 1704)
    op := w (o := 1704) (v := .ptr 0 712) (by decide) (fr 704)
    base := w (o := 704) (v := .var 58) (by decide) rfl
    dc := by
      show WordAt st.data.dmem (c.R + 1704#64 + 8#64) 8 (c.R + 1024#64).toNat
      rw [mc8]
      exact w (o := 1712) (v := .ptr 0 1032) (by decide) (fr 1024)
    bp := w (o := 1024) (v := .var 47) (by decide) hg.bp
    len := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 8) 8 (r.segs + 1)
      rw [dc, ← hlen]
      exact w (o := 1032) (v := .var 48) (by decide) rfl
    pr := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 16) 8 (c.R + 328#64).toNat
      rw [dc]
      exact w (o := 1040) (v := .ptr 0 336) (by decide) (fr 328)
    pv := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 24) 8 (c.R + 776#64).toNat
      rw [dc]
      exact w (o := 1048) (v := .ptr 0 784) (by decide) (fr 776)
    plo := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 32) 8 (c.R + 768#64).toNat
      rw [dc]
      exact w (o := 1056) (v := .ptr 0 776) (by decide) (fr 768)
    ga := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 40) 8 (c.R + 1744#64).toNat
      rw [dc]
      exact w (o := 1064) (v := .ptr 0 1752) (by decide) (fr 1744)
    sv := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 48) 8 c.ra.toNat
      rw [dc]
      exact w (o := 1072) (v := .ptr 4 0) (by decide) (p0 (n := 288) rfl)
    cv := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 56) 8 (c.ra + 24#64).toNat
      rw [dc]
      exact w (o := 1080) (v := .ptr 4 24) (by decide) (launch_ptr hg (n := 288) rfl 24)
    pl := by
      show WordAt st.data.dmem (c.R + 1024#64 + BitVec.ofNat 64 64) 8 c.pl.toNat
      rw [dc]
      exact w (o := 1088) (v := .ptr 2 0) (by decide) (p0 (n := 48) rfl) }

/-- **`par_lo` at `cLaunch`.** -/
theorem launch_parLo (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cLaunch P g st c.rel) {v : Nat}
    (hp : ParG v (g 59) (g 60)) : ParLoAt st.data.dmem (c.R + 768#64) v := by
  have h0 := (sc_at hA (pc_sc _ _ _ _)).2
  have w : ∀ (o x : Nat), (⟨0, o + 8, 4, .var x⟩ : Write) ∈ parW ++ pagesW ++ capW ++ envW →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 4 ((g x).toNat % 2 ^ 32) := fun o x hw ↦
    Merge.wordAt_low4 fun i hi ↦ by
      have k : st.data.dmem.get? ((cLaunch.envAt c.k g st.data).base 0 +
          BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf (g x) i) :=
        sc_known hA (w := ⟨0, o + 8, 4, .var x⟩)
          (List.mem_append_right _ (List.mem_append_right _ hw)) (j := i) hi
      rwa [h0, BitVec.ofNat_add, ← BitVec.add_assoc, Merge.frame_add c o] at k
  have h1 := w 768 59 (by decide)
  have h2 := w 772 60 (by decide)
  rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1
    rw [e2] at h2
    refine .inl ⟨h1, ?_⟩
    rw [show c.R + 768#64 + 4#64 = c.R + BitVec.ofNat 64 772 by rw [BitVec.add_assoc]; rfl]
    exact h2
  · exact .inr ⟨_, h1, e1, e2⟩

/-! ## `Launch` -/

/-- **`Launch` at `cLaunch`**, from `Ready`'s facts and part (b)'s (`PLaunch`), with what it gives
beside it (`LaunchFacts`). -/
theorem launch_of (hL : Layout c) {s t : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st0 : MachineState} (hR : Ready c s t yp p n es' bl own σ tb st0)
    (hP : PoolAt c σ tb (bl ++ own) st0.data.dmem) {it bp : BitVec 64} (h112 : WordAt st0.data.dmem (c.R + 112#64) 8 bp.toNat) {hm : MemHdrs}
    (hr : FxOk c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') bl)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cLaunch
      (PLaunch c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads)) g st c.rel) :
    ∃ (bl' own' : List Region) (σ' : RtState) (pg : Nat → BitVec 64),
      Launch c s t yp p n es' bl' own' σ' tb st ∧
      LaunchFacts c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
        (c.es0 ++ es') (g 58) pg bl' own' σ' st.data ∧ (∀ b ∈ own, b ∈ own') ∧
      ∃ pp : BitVec 64, WordAt st.data.dmem (c.R + 784#64) 8 pp.toNat ∧
        own' = launchOwn hm yp n c.threads (g 58) pp own := by
  set r : Fx := fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads
  obtain ⟨σ', nh, hM, hT, h61⟩ := hA.p
  -- the objects
  obtain ⟨hm1, X, T, hbl, hobj, hF, ept, hfull, hX⟩ := objsHeld_go hL hr hM
    (nh := nh) ((List.sublist_append_left _ _).trans
      (List.sublist_cons_self (g 58, 584 * r.segs) _)) hT.mem
  -- the blocks regrouped
  let bl' : List Region := X ++ (nh.blocks (GPow.new 0) ++ T)
  let own' : List Region := [(g 58, 584 * r.segs)] ++ (pagesBlk r.pages (g 57) ++
    (r.gh.blocks r.t ++ own))
  have hperm : List.Perm ((g 58, 584 * r.segs) :: newBlks r nh g ++ r.lv) (bl' ++ own') := by
    have h := launch_perm [(g 58, 584 * r.segs)] (nh.blocks (GPow.new 0))
      (pagesBlk r.pages (g 57)) X (r.gh.blocks r.t) T own
    rw [← hbl] at h
    exact h
  have hso : Sofar c σ' (bl' ++ own') tb st.data.dmem :=
    Merge.Sofar.congr hM.sofar fun b ↦ hperm.mem_iff.symm
  have hdisj : ProverAsm.Statement.TranscriptTier.Disjoint (bl' ++ own') :=
    ⟨fun b hb ↦ hM.disj.1 b (hperm.mem_iff.mpr hb),
      hperm.pairwise hM.disj.2 fun h ↦ Merge.apart_swap h⟩
  have hown : ∀ b ∈ own', b ∈ σ'.live ∧ 0 < b.2 := fun b hb ↦ by
    have hl := hso.live_of_lv (List.mem_append_right _ hb)
    exact ⟨hl, (hso.apart.2.2 b hl).2.2.2.2.1⟩
  have hout : (g 58, 584 * r.segs) ∈ own' := List.mem_append_left _ (List.mem_singleton_self _)
  have hin0 : ∀ b ∈ own, b ∈ own' := fun b hb ↦ List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ hb))
  have hsegs1 : segmentCount n c.threads + 1 < 2 ^ 64 := by
    obtain ⟨_, _, h80, -⟩ := hR.bounds
    exact Merge.wordAt8_lt h80
  have hlt : r.segs < 2 ^ 64 := Nat.lt_trans hr.segsLt (by norm_num)
  have hpg : r.pages < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.lt_trans hr.pagesLt (by norm_num))
  have hnbP : ∀ b ∈ pagesBlk r.pages (g 57), b ∈ (g 58, 584 * r.segs) :: newBlks r nh g :=
    fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  -- the frame's words
  have hw : ∀ {o x v : Nat}, (⟨0, o + 8, 8, .var x⟩ : Write) ∈ parW ++ pagesW ++ capW ++ envW →
      g x = BitVec.ofNat 64 v → v < 2 ^ 64 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
    fun {o x v} hw' e hv ↦ by
      have h := launch_word hA hw'
      have e' : ((Sym.var x).eval (cLaunch.envAt c.k g st.data)).toNat = v := by
        show (g x).toNat = v
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      rwa [e'] at h
  have h776 : WordAt st.data.dmem (c.R + 776#64) 8 r.pages :=
    hw (o := 776) (x := 55) (by decide) hM.ghosts.pages hpg
  have h792 : WordAt st.data.dmem (c.R + 792#64) 8 r.pages :=
    hw (o := 792) (x := 55) (by decide) hM.ghosts.pages hpg
  have h784 : WordAt st.data.dmem (c.R + 784#64) 8 (g 57).toNat :=
    launch_word hA (o := 784) (v := .var 57) (by decide)
  have h528 : WordAt st.data.dmem (c.R + 528#64) 8 r.segs :=
    hw (o := 528) (x := 61) (by decide) h61 hlt
  have h536 : WordAt st.data.dmem (c.R + 536#64) 8 (g 58).toNat :=
    launch_word hA (o := 536) (v := .var 58) (by decide)
  -- the copied pointers
  have hpt0 : ∀ i < r.pages, WordAt r.d (r.pt + BitVec.ofNat 64 (8 * i)) 8 (hm1.pg i).toNat :=
    fun i hi ↦ ept ▸ hF.mem.pages.ptr i hi
  have hcopy : ∀ i < r.pages, WordAt st.data.dmem (g 57 + BitVec.ofNat 64 (8 * i)) 8
      (hm1.pg i).toNat := fun i hi ↦ hT.copy i hi _ (hpt0 i hi)
  have hmem : MemAt st.data.dmem c.ma hm1.pt hm1.pg hm1.ctrl hm1.t yp.1 := by
    have h := hfull.mem
    exact ⟨h.pages, h.links, h.used, h.usedLe, h.counts⟩
  have hwenv : WorkerEnvAt st.data.dmem (launchEnv c (g 58) bp) (segmentCount n c.threads + 1) :=
    launch_wenv hA hM.ghosts hsegs1
  -- the bounds, in a block live at `Ready`
  obtain ⟨bp', h1, -, h3, h4, -⟩ := hR.bounds
  have ebp : bp' = bp := BitVec.eq_of_toNat_eq (h1.2.symm.trans h112.2)
  rw [ebp] at h3 h4
  have hbw : ∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem
      (bp + BitVec.ofNat 64 (8 * j)) 8 ((Pass.bs n c.threads).getD j 0) := fun j hj ↦
    (h3 j hj).of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hM.go.live_eq hL hr.sofar (hR.ownLive _ h4).1
        (ProverX64V3Clmul.Hints.inRange_off0
          (show 8 * j + i < 8 * (segmentCount n c.threads + 1) by omega))
  refine ⟨bl', own', σ', hm1.pg, ?_, ?_, hin0, g 57, h784, rfl⟩
  · exact {
      base := base_of_at2 hA (pc_sc _ _ _ _) hL hM.df hso
      pass := hR.pass
      passE := hR.passE
      slots := ⟨_, sc_headSlots hA (pc_sc _ _ _ _) hM.ghosts.base⟩
      pred := by
        obtain ⟨hc, hd, ha, h1, h2, h3, h4, h5⟩ := hR.pred
        exact ⟨hc, hd, ha, hM.go.pred hL hr.sofar h1 h2 (fun b hb ↦ (hR.ownLive b (h3 hb)).1)
          (fun b hb ↦ (hR.ownLive b (h4 hb)).1) fun b hb ↦ (hR.ownLive b (h5 hb)).1⟩
      mem := ⟨hm1.pt, hm1.pg, hm1.ctrl, hm1.t, hmem, h776, g 57, h784, hcopy⟩
      table := ⟨r.gh, hT.out⟩
      outs := ⟨g 58, (hso.apart.2.2 _ (hown _ hout).1).1, hout⟩
      segs := hM.go.word (o := 72) hR.segs fun i hi ↦ by unfold KeepO; omega
      ownLive := hown
      ownApart := hdisj
      env := ⟨hM.env hL hr, hM.go.argsEnv hR.pre hR.env.2⟩
      wenv := ⟨g 58, bp, hwenv, hout, hin0 _ h4, hbw⟩
      names := fun hs _ hv i hi ↦ by
        obtain ⟨_, hs', _, _, _, _, _, _, hRun, hE, -⟩ := hobj
        rw [show hs.ptr = hs'.ptr from
          BitVec.eq_of_toNat_eq (hv.2.1.2.symm.trans hRun.streams.2.1.2)]
        exact (hE i hi).2
      segJtTable := SegRun.Launch.segJtTable_of_pre hR.pre }
  · exact {
      go := hM.go
      table := hT.out
      tableOwn := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hb))
      out := hout
      outNew := hM.new _ List.mem_cons_self
      outCopy := fun pp hpp b hb ↦ by
        have e : pp = g 57 := BitVec.eq_of_toNat_eq (hpp.2.symm.trans h784.2)
        rw [e] at hb
        exact (List.pairwise_append.mp (List.pairwise_append.mp hdisj.2).2.1).2.2 _
          (List.mem_singleton_self _) b (List.mem_append_left _ hb)
      poolsTable := fun q hq ↦ (hR.pre.segPools.2.byte hq).2.2.2.2.1
      outVec := ⟨h528, h536⟩
      rbx := (hA.m.regs .rbx _ rfl).trans (outsSize_eval hM.ghosts.segs)
      parLo := launch_parLo hA hT.par
      env := hwenv
      objs := hobj
      pt := ⟨by rw [← ept]; exact hmem.pages.hdr.2, fun i hi ↦ by
        rw [← ept]
        exact hmem.pages.ptr i hi⟩
      copy := ⟨g 57, h776, h784, h792, fun b hb ↦ ⟨List.mem_append_right _
        (List.mem_append_left _ hb), fun x hx ↦ hM.apart (hnbP b hb) (hr.tableLv x hx),
        fun q hq hk ↦ hM.readsOff hL hr hk (.inr (hnbP b hb)) hq⟩, hcopy⟩
      pgs := fun i hi ↦ ⟨List.mem_append_left _ (hX i hi), fun q hq hk ↦
        hM.readsOff hL hr hk (x := (hm1.pg i, WalkMem.pageBytes))
          (.inl (by rw [hbl]; exact List.mem_append_left _ (hX i hi))) hq⟩
      mem := ⟨hm1.pt, hm1.ctrl, hm1.t, hmem⟩
      pool := hM.go.pool hL hr.sofar hso (fun b hb ↦ (List.mem_append.mp (hperm.mem_iff.mpr hb)).symm.imp id (hM.new b)) hP }

/-! ## Part (b) -/

/-- **Part (b)**: from `Ready` (1873) the machine stops or reaches `Launch` (2006), with what it
gives beside it (`LaunchFacts`), the function's blocks (`launchOwn`). The callees: `Prediction::own`,
`__rust_alloc`, `memcpy`, `GPow::new`. -/
theorem ready_launch (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hown : OwnSpecA c.rt (c.S + WalkMem.walkFrame - ownFrame))
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame))
    (hN : GPowNewSpecA c.rt (c.S + WalkMem.walkFrame - gpowNewFrame)) {s t : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {own : List Region}
    {σ : RtState} {tb : Option GPowHdr} (hR : Ready c s t yp p n es' bl own σ tb st)
    (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ (bl' own' : List Region) (σ' : RtState) (it bp ob : BitVec 64) (hm : MemHdrs)
        (pg : Nat → BitVec 64),
        FxOk c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl ∧
        Launch c s t yp p n es' bl' own' σ' tb st' ∧
        LaunchFacts c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
          (c.es0 ++ es') ob pg bl' own' σ' st'.data ∧ (∀ b ∈ own, b ∈ own') ∧ WordAt st'.data.dmem (c.R + 112#64) 8 bp.toNat ∧
        ∃ pp : BitVec 64, WordAt st'.data.dmem (c.R + 784#64) 8 pp.toNat ∧
          own' = launchOwn hm yp n c.threads ob pp own) st := by
  obtain ⟨it, hs⟩ := hR.slots
  obtain ⟨bp, h112, -⟩ := id hR.bounds
  have hObj : WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la yp (c.es0 ++ es') bl := hR.pre.objs
  obtain ⟨hm, hO⟩ := hObj.objs
  have hO' : ObjsIn c st.data.dmem hm yp (c.es0 ++ es') bl := hO
  have hr := fxOk_ready hR (hP.it_eq hs) bp hO'
  have hF : MemFullAt st.data.dmem c.ma hm yp.1 := by
    obtain ⟨_, _, _, _, _, _, h, -⟩ := hO'
    exact h
  have stop : ∀ {Q : MachineState → Prop} {s' : MachineState}, AllocAbort s' →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ Q st') s' := fun h ↦ .done _ (.inl h)
  refine Eventually.bind (ready_next hp hL hown hR hs h112 hF) fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨g1, h1⟩
  · exact stop h1
  -- from `cVec` on
  have tail : ∀ {s' : MachineState}, (∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cVec
      (PVec c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads)) g' s' c.rel) →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
        ∃ (bl' own' : List Region) (σ' : RtState) (it bp ob : BitVec 64) (hm : MemHdrs)
          (pg : Nat → BitVec 64),
          FxOk c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es')
            bl ∧ Launch c s t yp p n es' bl' own' σ' tb st' ∧
          LaunchFacts c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
            (c.es0 ++ es') ob pg bl' own' σ' st'.data ∧ (∀ b ∈ own, b ∈ own') ∧ WordAt st'.data.dmem (c.R + 112#64) 8 bp.toNat ∧
          ∃ pp : BitVec 64, WordAt st'.data.dmem (c.R + 784#64) 8 pp.toNat ∧
            own' = launchOwn hm yp n c.threads ob pp own) s' := by
    rintro s' ⟨g', h⟩
    refine Eventually.bind (vec_next hp hL hN hr h) fun s2 h2 ↦ ?_
    rcases h2 with h2 | ⟨g2, h2⟩
    · exact stop h2
    refine Eventually.bind (new_next hp hL hcpy hr h2) fun s3 h3 ↦ ?_
    rcases h3 with h3 | ⟨g3, h3⟩
    · exact stop h3
    refine Eventually.bind (take_next hp hL hcpy hr h3) fun s4 h4 ↦ ?_
    rcases h4 with h4 | ⟨g4, h4⟩
    · exact stop h4
    refine Eventually.bind (put_next hp hL hRA hr h4) fun s5 h5 ↦ ?_
    rcases h5 with h5 | ⟨g5, h5⟩
    · exact stop h5
    refine (outs_next hp hL hr h5).mono fun s6 h6 ↦ h6.imp id fun h6 ↦ ?_
    obtain ⟨g6, h6⟩ := h6
    obtain ⟨bl', own', σ', pg, h7, h8, h9⟩ := launch_of hL hR hP h112 hr h6
    exact ⟨bl', own', σ', it, bp, _, hm, pg, hr, h7, h8, h9.1, h8.go.word (o := 112) h112 fun i hi ↦ by unfold KeepO; omega, h9.2⟩
  refine Eventually.bind (own_next hp hL hRA hr h1) fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨g2, h2⟩ | h2
  · exact stop h2
  · refine Eventually.bind (pages_next hp hL hcpy hr h2) fun s3 h3 ↦ ?_
    rcases h3 with h3 | ⟨g3, h3⟩
    · exact stop h3
    exact Eventually.bind (copied_next hp hL h3) fun s4 h4 ↦ tail h4
  · exact tail h2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
