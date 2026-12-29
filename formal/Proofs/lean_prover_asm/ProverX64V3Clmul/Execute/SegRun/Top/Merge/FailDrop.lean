module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropMore
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailModel
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MidDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropMore
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDropPart

/-!
# `segments::run`'s merge (x86-64): a failed merge, to `Fail`

Part (e), the merge of output `j` failed (`MergeFailed`): the blocks the merge holds are freed, then
every output is dropped, to `Fail` (4355):

- 4332 (`FailB`): `start_of(r)`'s block (R12), if it has one; to 4339;
- 4339 (`FailA`): `end`'s block (the frame's word `128`), if it has one; to `MergeFail` (4345);
- 4345 to 4355 (`MergeFail.drop`): the outputs' base in RBX, their count in R14, then
  `drop_glue::<Out>` of each (`Merge.InDrop`'s `dropFirst`, whose code this loop repeats).

`MergeFail`: what this needs of memory where the merge failed, the outputs' facts among it
(`OutsHeld`, `SomeAt`); `MergeFailed.toFail` gives it. The frees and the drops are one run from that
memory (`Dropped`, the freed blocks its `xb`), so the cut's facts at `Fail` follow once
(`Dropped.post`).

Open hypothesis: `drop_glue::<Out>`'s contract (`OutDropSpec`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount segMachine bounds_length)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meets leaf_pc cond1 callsTo cZ cT
  cZ_eval cT_eval)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutDropSpec)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverAsm.Statement.RawVec

@[expose] public section

/-- 4345's shape: the outputs' base in RBX, their count in R14, to the loop. -/
def enterSp : List LSpec :=
  [⟨[], .at 4348, [], [(.rsp, .ptr 0 8), (.rbx, .load 0 32 8), (.r14, .load 0 24 8)]⟩]

/-- **What a failed merge's frees and drops need of memory `d`** (the runtime at `σ`): the call so
far, the function's blocks `bl` (the objects'), `own` and `xb` (the merge's, to free), the dispatch
failed, the objects holding some state, and the outputs, every one `Some`, their base at the frame's
word `24`, their end at `104`, their count at `16`. -/
structure MergeFail [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own xb : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) : Prop where
  sofar : Sofar c σ (bl ++ own ++ xb) tb d
  env : RunEnv c σ tb d
  saved : Saved c d
  pass : ∃ v, Pass c s t p n v ∧ yp = (ProverAsm.Model.Segments.execDriver c.plan).prepare v
    (ProverAsm.Model.Segments.reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it d
  failed : Failed c p n yp
  objs : ∃ w es'', ObjsHeld c σ tb d w (c.es0 ++ es'') bl
  live : ∀ b ∈ own ++ xb, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own ++ xb)
  kitOff : ∀ b ∈ xb, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q
  pool : SiteIn c σ tb (bl ++ own ++ xb) d
  links : ObPin.links → ExecOnce.LinksStatic d c.ma
  outs : ∃ (ob : BitVec 64) (obl : Nat → List Region),
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧
    OutsHeld c yp own ob obl (segmentCount n c.threads) d ∧
    (∀ i < segmentCount n c.threads, SomeAt c ob obl d i) ∧
    WordAt d (c.R + 24#64) 8 ob.toNat ∧
    WordAt d (c.R + 104#64) 8 (slot ob (segmentCount n c.threads)).toNat ∧
    WordAt d (c.R + 16#64) 8 (segmentCount n c.threads)

end

section

set_option Elab.async false

sym_walk wEnter := run code jumpTargets [4348] 4345 frS

sym_walk wLoopF := run code jumpTargets [4348, 4355] 4348 frS

sym_walk wLoopFRet := run code jumpTargets [4348, 4355] 4352 frS

theorem enter_meets : ∃ lv, run code jumpTargets [4348] 4345 frS = some lv ∧
    meets lv enterSp = true := ⟨_, wEnter, by decide⟩

theorem loopF_meets : ∃ lv, run code jumpTargets [4348, 4355] 4348 frS = some lv ∧
    meets lv (firstSp 4352) = true := ⟨_, wLoopF, by decide +kernel⟩

theorem loopFRet_meets : ∃ lv, run code jumpTargets [4348, 4355] 4352 frS = some lv ∧
    meets lv (firstRetSp 4348) = true := ⟨_, wLoopFRet, by decide⟩

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab bb xb : List Region} {σ : RtState}
  {tb : Option GPowHdr} {d : DataMem} {st : MachineState}

/-! ## From the failed merge -/

/-- **`MergeFail` where the merge of output `j` failed.** -/
theorem MergeFailed.toFail [ObPin] {i : Nat} (h : MergeFailed c i s t yp p n j es' bl own ab xb σ tb st) :
    MergeFail c s t yp p n es' bl own xb σ tb st.data.dmem := by
  obtain ⟨s', gs, w, g, gj, ob, obl, hO, hno, r, hobj⟩ := h.model
  have hlen := hO.len
  have hbs : (Pass.bs n c.threads).length - 1 = gs.length := by
    unfold Pass.bs
    rw [bounds_length, hlen, Nat.add_sub_cancel]
  have hfail : Failed c p n yp := .inr ⟨s', gs, hO.segs,
    mergeAll_none hO.merged hO.gj' (by rw [hbs]; exact hno)⟩
  have hsome : ∀ i < gs.length, SomeAt c ob obl st.data.dmem i := fun i hi ↦ by
    by_cases e : i = j
    · subst e
      obtain ⟨⟨x, hx, -⟩, hH, -⟩ := hO.out
      exact ⟨gj, ⟨x, hx⟩, hH⟩
    · have ho := hO.others i gs[i] e (List.getElem?_eq_getElem hi)
      dsimp only at ho
      obtain ⟨⟨x, hx, -⟩, hH, -⟩ := ho
      exact ⟨_, ⟨x, hx⟩, hH⟩
  refine ⟨h.env.base.sofar, h.env.env.1, h.env.base.saved, h.env.pass, h.passE, h.env.slots, hfail,
    ⟨_, _, hobj⟩, h.env.ownLive, h.env.disj, h.kitOff, h.env.site, hO.blocks.2.links, ob, obl, ?_⟩
  rw [← hlen]
  exact ⟨hO.blocks.1, hO.blocks.2.toOutsHeld, hsome, hO.words.1, hO.words.2.1, hO.words.2.2.1⟩

/-- A block to free is none of the function's others. -/
theorem MergeFail.not_own [ObPin] (h : MergeFail c s t yp p n es' bl own xb σ tb d) {z : Region}
    (hz : z ∈ xb) : z ∉ own := fun hzo ↦
  not_apart_self (h.live z (List.mem_append_right _ hz)).2
    ((List.pairwise_append.mp h.disj.2).2.2 z (List.mem_append_right _ hzo) z hz)

/-- The blocks to free are distinct. -/
theorem MergeFail.nodup [ObPin] (h : MergeFail c s t yp p n es' bl own xb σ tb d) : xb.Nodup :=
  (List.pairwise_append.mp h.disj.2).2.1.imp_of_mem fun {a b} ha _ hab e ↦ by
    subst e
    exact not_apart_self (h.live a (List.mem_append_right _ ha)).2 hab

/-- **The drops' site.** -/
theorem MergeFail.site [ObPin] (h : MergeFail c s t yp p n es' bl own xb σ tb d) {ob : BitVec 64}
    {obl : Nat → List Region} (hob : (ob, outBytes * segmentCount n c.threads) ∈ own)
    (hO : OutsHeld c yp own ob obl (segmentCount n c.threads) d) :
    DropSite c (segmentCount n c.threads) ob obl xb (bl ++ own ++ xb) σ tb d := by
  exact .of_held h.sofar h.env (fun b hb ↦ by simp [hb]) hob hO
    (fun b hb ↦ List.mem_append_right _ hb) (fun b hb ↦ h.not_own hb) fun q hq ⟨b, hb, hin⟩ ↦
      hq.elim (h.kitOff b hb q hin).1 (h.kitOff b hb q hin).2

/-! ## The outputs' drops -/

/-- **From 4345** (`MergeFail`), the blocks `xb` freed since `d` (`hrun`, no frame word written):
every output dropped, to `Fail`; or a stop. -/
theorem MergeFail.drop [ObPin] (hp : Placed code c.k) (hL : Layout c)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    (h : MergeFail c s t yp p n es' bl own xb σ tb d) (hpc : st.pc = Host.addrOf (c.k + 4345))
    (hrsp : rspOf st.data = c.R) (hdf : st.data.df = false)
    (hrun : ∃ bs σ1, (∀ b, b ∈ bs ↔ b ∈ xb) ∧ Drops c [] σ d bs σ1 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st := by
  obtain ⟨ob, obl, hob, hO, hs, h24, h104, h16⟩ := h.outs
  have hX := h.site hob hO
  obtain ⟨bs, σ1, hbs, D⟩ := hrun
  have hW : Below [] := fun _ h ↦ (List.not_mem_nil h).elim
  have hbX : ∀ b ∈ bs, b ∈ bl ++ own ++ xb := fun b hb ↦ hX.xSub b ((hbs b).mp hb)
  have fw : ∀ {o v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) 8 v → o + 8 ≤ 2448 →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun hw hon ↦
    WordAt.of_agree hw (D.frame_eq hX hW hbX hon fun _ h ↦ (List.not_mem_nil h).elim)
  have hD : Dropped c [] (segmentCount n c.threads) ob obl xb σ d
      (fun t ↦ segmentCount n c.threads < t ∨ t < 0) st.data := by
    refine ⟨hrsp, hdf, ⟨bs, σ1, fun b ↦ (hbs b).trans ⟨.inl, fun h ↦ h.elim id ?_⟩, D⟩,
      fw (o := 24) h24 (by decide), fw (o := 104) h104 (by decide),
      fw (o := 192) hO.cap (by decide)⟩
    rintro ⟨i, hi, hS | hS, -⟩
    · exact absurd hS (Nat.lt_asymm hi)
    · exact absurd hS (Nat.not_lt_zero i)
  obtain ⟨m, hm⟩ : ∃ m, 0 + (m + 1) = segmentCount n c.threads := by
    obtain ⟨v, hv, -⟩ := h.pass
    have h2 := (ProverAsm.Model.Segments.prep_segs hv.prep).1
    exact ⟨segmentCount n c.threads - 1, by omega⟩
  -- the loop's entry
  have hwf : (frEnv c st.data 0).WFRo := frEnv_wf (hD.frame_mapped hX)
  have e24 : (Sym.load 0 32 8).eval (frEnv c st.data 0) = slot ob 0 :=
    ((frame_load (frEnv_base st.data 0) (o := 24) hD.base).trans (ofNat_toNat' _)).trans
      (slot_zero ob).symm
  have e16 : (Sym.load 0 24 8).eval (frEnv c st.data 0) = BitVec.ofNat 64 (m + 1) := by
    rw [← Nat.zero_add (m + 1), hm]
    exact frame_load (frEnv_base st.data 0) (o := 16) (fw (o := 16) h16 (by decide))
  refine walk_meets hp enter_meets hwf (r := 0) rfl rfl hpc (frEnv_match hrsp)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, -, hpc1⟩ := hl
  simp only [enterSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  subst hsp
  refine (dropFirst hp hX hdrop hW loopF_meets loopFRet_meets (Nat.le_refl _) hs m 0 st1 hm
    (leaf_pc his rfl hpc1) ((his.reg hM (r := .rbx) (v := .load 0 32 8) (by simp)).trans e24)
    ((his.reg hM (r := .r14) (v := .load 0 24 8) (by simp)).trans e16)
    (hD.congr (fun _ ↦ Iff.rfl) (hM.dmem_eq_ro hwf his.2.2.1)
      ((his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _))
      (hM.df.trans hdf))).mono fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hD2⟩
  · exact .inl h2
  obtain ⟨w, es'', hw⟩ := h.objs
  obtain ⟨own', σ', hsub, hsite, hl, hF⟩ := hD2.post hL hW (fun _ _ _ h ↦ (List.not_mem_nil h).elim)
    (fun _ _ _ h ↦ (List.not_mem_nil h).elim) hX
    (fun x ↦ by simp only [List.mem_append, or_assoc]) h.saved h.slots hO.sub
    (fun y hy z hz ↦ by
      have hdj := List.pairwise_append.mp h.disj.2
      rcases hz with hz | hz
      · exact (List.pairwise_append.mp hdj.1).2.2 y hy z hz
      · exact hdj.2.2 y (List.mem_append_left _ hy) z hz)
    (fun _ hz ↦ h.not_own hz) (fun b hb ↦ h.live b (List.mem_append_left _ hb))
    (LoopEntry.disjoint_append_iff.mp h.disj).1 hO.held hw
    (fun i hi ↦ .inl (.inr hi)) hpc2
  exact .inr ⟨own', σ', hsub, hF.base, h.pass, h.passE, hF.slots, h.failed, hF.env,
    ⟨w, es'', hF.objs⟩, hF.ownLive, hF.disj, hF.held, hsite h.pool, fun hk ↦ (h.links hk).kept hl⟩

/-! ## The frees -/

/-- The frees' run is the drops' (`Drops`), no frame word written. -/
theorem drops_of_frees (hso : Sofar c σ (bl ++ own ++ xb) tb st.data.dmem) {EW : BitVec 64 → Prop}
    {bs : List Region} {σ1 : RtState} {m : MachineData}
    (D : Ends.DroppingH c.rt (c.S + WalkMem.walkFrame) c.R σ EW Ends.NoX st.data bs σ1 m) :
    Drops c [] σ st.data.dmem bs σ1 m.dmem := by
  have hF : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ σ1 (fun p ↦ c.callStk p ∨ InWords c [] p)
      (InRegions bs) (c.virt st.data.dmem) (c.virt m.dmem) := by
    have h := D.frame.mono (W' := fun p ↦ c.callStk p ∨ InWords c [] p) (G' := InRegions bs)
      (fun p hp ↦ .inl (c.callStk_of_CS (hp.resolve_right id))) fun _ hp ↦ hp
    unfold ProverX64V3Clmul.KeccakGkr.Frame at h ⊢
    exact h
  have hnd := nodup_live hso.apart
  refine ⟨hF, fun x ↦ ?_, fun p hp hn ↦ D.hole p hp hn⟩
  rw [D.live]
  constructor
  · intro hx
    exact .inl ⟨(Ends.eraseAll_sublist bs σ.live).subset hx, fun hb ↦
      Ends.not_mem_eraseAll (List.nodup_iff_count_le_one.mp hnd x) hb hx⟩
  · rintro (⟨hx, hb⟩ | hx)
    · exact ProverX64V3Clmul.KeccakGkr.mem_eraseAll hx hb
    · exact absurd hx List.not_mem_nil

/-- **A test and its free** (`freeSp`), from directive `i` to `i'`: nothing to free (`bs = []`) or the
block `x` points at. -/
theorem free_step (hp : Placed code c.k) (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    {me : MachineData} (B : Ends.Base c.rt (c.S + WalkMem.walkFrame) 2456 c.R σ xb me)
    {EW : BitVec 64 → Prop} {ds : List Region} {σ1 : RtState}
    (D : Ends.DroppingH c.rt (c.S + WalkMem.walkFrame) c.R σ EW Ends.NoX me ds σ1 st.data)
    (hd : ∀ x ∈ ds, x ∈ xb) {i i' : Nat} {T : List Nat} {cnd : SBool} {x : Sym}
    (hw : ∃ lv, run code jumpTargets T i failS = some lv ∧ meets lv (freeSp cnd x i') = true)
    (hpc : st.pc = Host.addrOf (c.k + i)) {bs : List Region}
    (hc : let E := Ends.denv 2456 c.R st.data [] (Host.addrOf (c.k + i')).toBitVec
      (cnd.eval E = true ∧ bs = []) ∨
        cnd.eval E = false ∧ ∃ b, bs = [b] ∧ x.eval E = b.1 ∧ b ∈ xb ∧ b ∈ σ1.live)
    {Q : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = Host.addrOf (c.k + i') →
      Ends.DroppingH c.rt (c.S + WalkMem.walkFrame) c.R σ EW Ends.NoX me (ds ++ bs) σ' st'.data →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  dsimp only at hc
  have hwf := D.wf B hd (ex := []) (ret := (Host.addrOf (c.k + i')).toBitVec) (by simp) (by simp)
  have hm := D.dmatch (F := 2456) (ret := (Host.addrOf (c.k + i')).toBitVec) (ws := []) (by simp)
  refine walk_meets hp hw hwf rfl (by simp [callsTo, freeSp]) hpc hm fun sp hsp lf st' his hl ↦ ?_
  obtain ⟨hm', hcd, hst⟩ := hl
  simp only [freeSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have h1 := cond1 his hcd rfl
    rcases hc with ⟨-, rfl⟩ | ⟨h2, -⟩
    · refine cont st' σ1 (leaf_pc his rfl hst) ?_
      rw [List.append_nil]
      exact D.of_leaf hwf his hm' rfl (by simp)
    · exact absurd (h1.symm.trans h2) (by decide)
  · have h1 := cond1 his hcd rfl
    rcases hc with ⟨h2, -⟩ | ⟨-, b, rfl, hx, hbx, hb⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact D.free_leaf hfree B hd hwf ⟨hm', hcd, hst⟩ his.2.1 D.free_got his.2.2.1
        (his.2.2.2 (.rsp, .ptr 0 0) (by simp)) (his.2.2.2 (.rdi, x) (by simp)) hx hbx hb
        fun st2 σ2 hpc2 D2 _ ↦ cont st2 σ2 hpc2 D2

/-- **From 4339**, the blocks `ds` freed since `me`: `end`'s block `ab` freed, then the drops. -/
theorem failA_run [ObPin] (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {st0 : MachineState}
    (h : MergeFail c s t yp p n es' bl own xb σ tb st0.data.dmem)
    (B : Ends.Base c.rt (c.S + WalkMem.walkFrame) 2456 c.R σ xb st0.data) {b : Nat}
    (hA : AEnd c p b ab st0.data.dmem)
    (hnn : min p.at2.cursors.length p.dcur.length < 2 ^ 60 ∧
      WordAt st0.data.dmem (c.R + 224#64) 8 (min p.at2.cursors.length p.dcur.length))
    {EW : BitVec 64 → Prop} {ds : List Region} {σ1 : RtState}
    (D : Ends.DroppingH c.rt (c.S + WalkMem.walkFrame) c.R σ EW Ends.NoX st0.data ds σ1 st.data)
    (hds : ∀ x, x ∈ ds ++ ab ↔ x ∈ xb) (hno : ∀ x ∈ ab, x ∉ ds)
    (hpc : st.pc = Host.addrOf (c.k + 4339)) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st := by
  have hd : ∀ x ∈ ds, x ∈ xb := fun x hx ↦ (hds x).mp (List.mem_append_left _ hx)
  obtain ⟨a, h128, h0, h1, -⟩ := hA
  obtain ⟨hlt, h224⟩ := hnn
  have e224 : (Sym.load 0 232 8).eval (Ends.denv 2456 c.R st.data []
      (Host.addrOf (c.k + 4345)).toBitVec) =
        BitVec.ofNat 64 (min p.at2.cursors.length p.dcur.length) :=
    D.toDropping.load_slot B hd (o := 224) (by decide) h224
  have e128 : (Sym.load 0 136 8).eval (Ends.denv 2456 c.R st.data []
      (Host.addrOf (c.k + 4345)).toBitVec) = a :=
    (D.toDropping.load_slot B hd (o := 128) (by decide) h128).trans (ofNat_toNat' a)
  have hz : min p.at2.cursors.length p.dcur.length < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  refine free_step hp hfree B D hd failA_meets hpc (bs := ab) ?_ fun st1 σ2 hpc1 D1 ↦
    h.drop hp hL hdrop hpc1 D1.rsp D1.df ⟨ds ++ ab, σ2, hds, drops_of_frees h.sofar D1⟩
  dsimp only
  rw [cZ_eval, e224]
  rcases Nat.eq_zero_or_pos (min p.at2.cursors.length p.dcur.length) with e | e
  · exact .inl ⟨decide_eq_true ((Ends.ofNat_eq_zero hz).mpr e), h0 e⟩
  · refine .inr ⟨decide_eq_false fun hc ↦ Nat.ne_of_gt e ((Ends.ofNat_eq_zero hz).mp hc), _, h1 e,
      e128, ?_⟩
    have hm : (a, 8 * min p.at2.cursors.length p.dcur.length) ∈ ab := by
      rw [h1 e]
      exact List.mem_singleton_self _
    refine ⟨(hds _).mp (List.mem_append_right _ hm), ?_⟩
    rw [D.live]
    exact ProverX64V3Clmul.KeccakGkr.mem_eraseAll (h.live _ (List.mem_append_right _
      ((hds _).mp (List.mem_append_right _ hm)))).1 (hno _ hm)

/-- **From `FailA`** (4339): to `Fail`, or a stop. -/
theorem FailA.next [ObPin] (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    (h : FailA c s t yp p n j es' bl own ab σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st := by
  have hF := MergeFailed.toFail h
  have hb := h.env.base
  have B := hF.sofar.toBase rfl hb.at'.2 hb.df (fun x hx ↦ List.mem_append_right _ hx) hF.nodup
  exact failA_run hp hL hfree hdrop hF B h.aEnd ⟨h.env.setup.1, h.env.setup.2.1⟩
    (B.droppingH (EW := Ends.NoX)) (fun x ↦ by rw [List.nil_append]) (fun _ _ ↦ List.not_mem_nil)
    hb.at'.1

/-- **From `FailB`** (4332): `start_of(r)`'s block freed, then as from `FailA`. -/
theorem FailB.next [ObPin] (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame))
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    (h : FailB c s t yp p n j es' bl own ab bb σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb st') st := by
  have hF := MergeFailed.toFail h.failed
  have hb := h.failed.env.base
  have B := hF.sofar.toBase rfl hb.at'.2 hb.df (fun x hx ↦ List.mem_append_right _ hx) hF.nodup
  have hnd := List.nodup_append.mp hF.nodup
  refine free_step hp hfree B (B.droppingH (EW := Ends.NoX)) (fun x hx ↦ (List.not_mem_nil hx).elim)
    failB_meets hb.at'.1 (bs := bb) ?_ fun st1 σ1 hpc1 D1 ↦
      failA_run hp hL hfree hdrop hF B h.failed.aEnd ⟨h.failed.env.setup.1, h.failed.env.setup.2.1⟩
        D1 (fun x ↦ by simp only [List.nil_append, List.mem_append, or_comm])
        (fun x hx hx' ↦ hnd.2.2 x hx x (by rwa [List.nil_append] at hx') rfl) hpc1
  dsimp only
  rw [cT_eval]
  have e14 : (Sym.reg .r14).eval (Ends.denv 2456 c.R st.data []
      (Host.addrOf (c.k + 4339)).toBitVec) = reg st.data .r14 := rfl
  rw [e14]
  by_cases e : reg st.data .r14 = 0#64
  · exact .inl ⟨decide_eq_true e, h.b.1 e⟩
  · have hm := h.b.2 e ▸ List.mem_singleton_self (reg st.data .r12, 8 * (reg st.data .r14).toNat)
    exact .inr ⟨decide_eq_false e, _, h.b.2 e, rfl, List.mem_append_right _ hm,
      (hF.live _ (List.mem_append_right _ (List.mem_append_right _ hm))).1⟩

end

#guard_axioms FailA.next

#guard_axioms FailB.next

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
