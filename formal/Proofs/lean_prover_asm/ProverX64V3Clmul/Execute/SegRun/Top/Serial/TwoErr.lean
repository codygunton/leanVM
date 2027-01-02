module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FreeStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.RetKit
public import ProverAsm.Model.Segments.PrepDet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.NoneDrops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsGrow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksT
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksT

/-!
# `segments::run`'s serial part (x86-64): the way out after an error

`ErrS`: the error in the result, the function's own blocks not yet given back. `ErrS.free`: `free` of one of them. `err_4816`: from the error's
copy in the walk to iteration 2 to the epilogue: `frame1` and iteration 1's cursors given back.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap VecHdr VecHdrAt Disjoint)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverAsm.Model.Execute (WalkState Stream ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops Walk execInterp execDriver prep walk_walk)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq Frame.mono)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (Same)

@[expose] public section

/-- **The error `e` in the result**, its strings' blocks `eb`; the run's parts taken; the `Mem` and the steps' `Vec` whole, in the blocks
`bl`; an empty links' table's control group off the runtime's bytes, the stack and the function's own blocks `own`. -/
structure ErrM [Host] [LanesPin] (c : Ctx) (e : ExecError) (eb bl own : List Region) (σ : RtState) (d : DataMem) : Prop where
  err : ErrAt d c.res eb
  is : ErrIs d c.res e
  run : RunTaken d c.ra
  mem : ∃ (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem GPow) (hk : VecHdr) (n : Nat), MemFullAt d c.ma hm y ∧
    VecHdrAt d c.la hk n ∧ bl = hm.blocks y ++ hk.block lanesBytes ∧ (hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧
      BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧ (∀ r ∈ (c.ma, memBytes) :: bl, Apart hm.ctrl 16 r.1 r.2) ∧
      ∀ q, InRange hm.ctrl 16 q → Safe c σ d q ∧ ¬ InRegions own q)
  /-- With `LanesPin.on`: the steps' `Vec` has an aligned pointer, not null. -/
  lanes : LanesPin.on → LanesForm d c.la

/-- **At the template `A`** after an error, the own blocks `own` not yet given back. -/
structure ErrS [Host] [LanesPin] (c : Ctx) (e : ExecError) (eb bl own : List Region) (tb : Option GPowHdr) (σ : RtState) (A : Cut2)
    (g : Nat → BitVec 64) (st : MachineState) : Prop where
  at2 : At2 c.k c.m0 frameSize (Out c) NoH A (fun _ _ ↦ True) g st c.rel
  baseG : BaseG c (itOf c) g
  df : st.data.df = false
  sofar : Sofar c σ (own ++ (bl ++ eb)) tb st.data.dmem
  disj : Disjoint (own ++ (bl ++ eb))
  pool : PoolAt c σ tb (own ++ (bl ++ eb)) st.data.dmem
  err : ErrM c e eb bl own σ st.data.dmem

end

public section

variable [Host] {c : Ctx} {e : ExecError} {eb bl own own' lv : List Region} {b : Region} {tb : Option GPowHdr} {σ σ' : RtState}
  {A B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {d d' : DataMem} {S : SState}

/-- `Sofar` for fewer of the call's blocks. -/
theorem sofar_sub {lv' : List Region} (h : Sofar c σ lv tb d) (hlv : ∀ b ∈ lv', b ∈ lv) : Sofar c σ lv' tb d :=
  { h with
    swap := h.swap.sub fun b hb ↦ (List.mem_append.mp hb).elim (fun h' ↦ List.mem_append_left _ (hlv b h')) (List.mem_append_right _)
    handed := fun b hb ↦ h.handed b (hlv b hb)
    fresh := fun b hb ↦ h.fresh b (hlv b hb)
    wOk := fun p hp ↦ h.wOk p (hp.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r,
      (List.mem_append.mp hr).elim (List.mem_append_left _) fun h' ↦ List.mem_append_right _ (hlv r h'), hin⟩) }

/-- **The error's facts across a step** off every safe byte but the own block `b`'s. -/
theorem ErrM.move [LanesPin] (h : ErrM c e eb bl own σ d) (hL : Layout c) (hso : Sofar c σ lv tb d) (hb : b ∈ lv) (hd : Disjoint bl)
    (hbl : ∀ r ∈ bl, r ∈ lv ∧ Apart r.1 r.2 b.1 b.2) (hbo : b ∈ own) (hs : Same c σ σ' [b] d d') (ho : ∀ r ∈ own', r ∈ own) :
    ErrM c e eb bl own' σ' d' := by
  have hbσ := hso.live_of_lv hb
  have hnwb := (hso.apart.2.2 b hbσ).2.1
  have one : ∀ {p}, InRegions [b] p → InRange b.1 b.2 p := fun ⟨x, hx, hin⟩ ↦ List.mem_singleton.mp hx ▸ hin
  have obj : ∀ r ∈ objRegions c, ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p := fun r hr p hp ↦
    (hs p (hso.obj_safe hL hr hp) fun hq ↦
      not_inRange_of_apart' (hso.objsLive r hr b hbσ) (hL.objs_noWrap r hr) hnwb hp (one hq)).2
  have hres := obj (c.res, walkResBytes) List.mem_cons_self
  have hma := obj (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hra := obj (c.ra, runBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hla := obj (c.la, 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hcp : ∀ i < 104, d'.get? (c.res + BitVec.ofNat 64 i) = d.get? (c.res + BitVec.ofNat 64 i) := fun i hi ↦
    hres _ (inRange_off0 hi)
  obtain ⟨hm, y, hk, n, hM, hV, rfl, hG⟩ := h.mem
  have hbs : ∀ r ∈ hm.blocks y ++ hk.block lanesBytes, ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p := fun r hr p hp ↦
    (hs p (hso.live_safe (hso.live_of_lv (hbl r hr).1) hp) fun hq ↦
      not_inRange_of_apart' (hbl r hr).2 (hd.1 r hr) hnwb hp (one hq)).2
  have hg : ∀ h0 : hm.t.mask = 0, ∀ q, InRange hm.ctrl 16 q → Safe c σ' d' q ∧ d'.get? q = d.get? q := fun h0 q hq ↦ by
    obtain ⟨h1, h2⟩ := (hG h0).2.2.2 q hq
    exact hs q h1 fun hq' ↦ h2 ⟨b, hbo, one hq'⟩
  refine ⟨errAt_move h.err hcp, errIs_move h.is hcp, runTaken_of_agree h.run hra, ⟨hm, y, hk, n, ?_,
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hV hla, rfl, fun h0 ↦ ?_⟩, fun hL ↦ (h.lanes hL).of_agree hla⟩
  · refine MemFullAt.agree hM ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, (LoopEntry.disjoint_append_iff.mp hd).1.2⟩⟩
      (fun h0 ↦ ⟨(hG h0).1, (hG h0).2.1⟩) (fun h0 q hq ↦ (hG h0).2.2.1 q ?_) fun p hp ↦ ?_
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hL.objs_noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hd.1 r (List.mem_append_left _ hr)
    · exact hso.objsLive _ (List.mem_cons_of_mem _ List.mem_cons_self) r
        (hso.live_of_lv (hbl r (List.mem_append_left _ hr)).1)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          ((hm.blocks_perm y).mem_iff.mpr (List.mem_append_left _ hq)))
    · rcases hp with ⟨r, hr, hin⟩ | ⟨h0, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hma p hin
        · exact hbs r (List.mem_append_left _ hr) p hin
      · exact (hg h0 p hin).2
  · obtain ⟨a1, a2, a3, a4⟩ := hG h0
    exact ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ (hg h0 _ (inRange_off0 (by simpa using hi))).2, a3,
      fun q hq ↦ ⟨(hg h0 q hq).1, fun ⟨x, hx, hin⟩ ↦ (a4 q hq).2 ⟨x, ho x hx, hin⟩⟩⟩

/-- **`free` of an own block after an error**, between two templates without windows. -/
theorem ErrS.free [LanesPin] (G : Lib c) (h : ErrS c e eb bl (b :: own) tb σ A g st) (hAr : A.regions g = baseRegions c) {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write} (hBe : B = sc i' regs' words' (ret := ret'))
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : FrLim lim)
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "free" i')) (hrdi : reg st1.data .rdi = b.1)
    (hok : callOk2 [] [] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered [] (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ σ', ErrS c e eb bl own tb σ' B g st2) st1 := by
  have hso : Sofar c σ (b :: (own ++ (bl ++ eb))) tb st.data.dmem := h.sofar
  have hdis : Disjoint (b :: (own ++ (bl ++ eb))) := h.disj
  have hbσ := hso.live_of_lv List.mem_cons_self
  have hap := (List.pairwise_cons.mp hdis.2).1
  have hnd : b ∉ own ++ (bl ++ eb) := fun hq ↦ not_apart_self (hso.apart.2.2 b hbσ).2.2.2.2.1 (hap b hq)
  refine (sc_free0 G.pre G.layout G.free hBe h.baseG h.at2 hAr hso h.df hm hrsp hw hlim hpc List.mem_cons_self hrdi
    (lv' := own ++ (bl ++ eb)) (fun y ↦ ⟨fun hy ↦ ⟨List.mem_cons_of_mem _ hy, fun e ↦ hnd (e ▸ hy)⟩, fun ⟨hy, hn⟩ ↦
      (List.mem_cons.mp hy).resolve_left hn⟩) (σs := []) (fun _ hq ↦ absurd hq List.not_mem_nil) hok hcv).mono fun st2 hB ↦ ?_
  rw [Merge.gC_nil] at hB
  obtain ⟨hg2, hdf2, d1, σ', hl, F, hso2, hsw⟩ := hB.p
  have hs : Same c σ σ' [b] st.data.dmem st2.data.dmem := fun p hp hn ↦ by
    have hs1 : (d1.get? p).isSome = true := hl.kept p hp.1.2
    have hb' : ¬ InRange b.1 b.2 p := fun h ↦ hn ⟨b, List.mem_singleton_self _, h⟩
    have e2 : st2.data.dmem.get? p = d1.get? p :=
      F.get_eq hp.1.1 (fun h ↦ hp.2 (scratchRet_of_scratch (c.call_scratch h))) hb' hs1
    refine ⟨⟨⟨fun ho ↦ ?_, by rw [e2]; exact hs1⟩, hp.2⟩, e2.trans (hl.out p hp.2)⟩
    rcases F.2.2.2.2.1 p ho with h' | h' | h'
    · exact hp.1.1 h'
    · exact isSome_isNone hs1 h'
    · exact hb' h'
  have F1 : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions [b]) (c.virt d1) (c.virt st2.data.dmem) :=
    F.mono (fun _ hq ↦ c.call_scratch hq) fun _ hq ↦ ⟨b, List.mem_singleton_self _, hq⟩
  exact ⟨σ', { hB with p := trivial }, hg2, hdf2, hso2,
    ⟨fun r hr ↦ hdis.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hdis.2).2⟩,
    (h.pool.leaf G.layout hso hl h64).frees G.layout hl.sofar hso2
      (fun y hy ↦ List.mem_singleton.mp hy ▸ List.mem_cons_self) (fun y hy ↦ List.mem_cons_of_mem _ hy) F1 hsw
      (sc_headSlots hB hBe hg2).inTask,
    h.err.move G.layout hso List.mem_cons_self (LoopEntry.disjoint_append_iff.mp (LoopEntry.disjoint_append_iff.mp
        ⟨fun r hr ↦ hdis.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hdis.2).2⟩).2.1).1
      (fun r hr ↦ have hr' := List.mem_append_right own (List.mem_append_left eb hr)
        ⟨List.mem_cons_of_mem _ hr', ProverX64V3Clmul.KeccakGkr.apart_symm (hap r hr')⟩) List.mem_cons_self hs
      fun r hr ↦ List.mem_cons_of_mem _ hr⟩

/-! ## The leaves -/

omit [Host] in
theorem limR_fr : FrLim limR ∧ (limR.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true := by decide

omit [Host] in
/-- To 4806: nothing written, the error's words in RCX and RAX. -/
theorem t3_err : wT3.S0.mem = [] ∧ wT3.S0.reg .rsp = some (.ptr 0 8) ∧ wT3.S0.reg .rcx = some (.var 103) ∧
    wT3.S0.reg .rax = some (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 104))) ∧
    wT3.S0.reg .r14 = some (.var 64) ∧ stFree none w3.S = true := by
  decide +kernel

omit [Host] in
/-- To 4816: the error's 104 bytes copied, nothing else written. -/
theorem tE_leaf : ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.copiesAt' wTE.S0.mem 1 0 104 1032 = true ∧
    writesWithin wTE.S0 [(1, 0, 104)] = true ∧ edgeOk2 [] ceE ce0 13 wTE.S0 [(1, 0, 104)] = true ∧
    (ceE.dirty ++ [(1, 0, 104)]).all (covered [] [] ceE ce0) = true := by
  decide +kernel

omit [Host] in
/-- The two `free`s. -/
theorem t0_leaves : stFree none ce0.S = true ∧ stFree none ce1.S = true ∧
    (writesWithin wT0.S0 [] = true ∧ edgeOk2 [] (ce0.withRet 4821) ce1 13 wT0.S0 [] = true ∧
      ((ce0.withRet 4821).dirty ++ []).all (covered [] [] (ce0.withRet 4821) ce1) = true) ∧
    (writesWithin wT0.S1 limR = true ∧ wT0.S1.reg .rsp = some (.ptr 0 0) ∧ wT0.S1.reg .rdi = some (.var 90) ∧
      callOk2 [] [] [] (ce0.withRet 4821) ce1 13 wT0.S1 limR [] [] = true ∧
      ((ce0.withRet 4821).dirty ++ limR ++ []).all (covered [] (exOf [] []) (ce0.withRet 4821) ce1) = true) ∧
    (writesWithin wT1.S1 limR = true ∧ wT1.S1.reg .rsp = some (.ptr 0 0) ∧ wT1.S1.reg .rdi = some (.var 65) ∧
      callOk2 [] [] [] (ce1.withRet 4827) ce2 13 wT1.S1 limR [] [] = true ∧
      ((ce1.withRet 4827).dirty ++ limR ++ []).all (covered [] (exOf [] []) (ce1.withRet 4827) ce2) = true) ∧
    wT2.S0.mem = [] ∧ wT2.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

omit [Host] in
/-- The words' values depend on the ghosts alone. -/
theorem w3W_ev [Host] {E E' : Env} (h : E.vars = E'.vars) : ∀ w ∈ w3W, w.v.eval E = w.v.eval E' := by
  intro w hw
  simp only [w3W, a1cW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lo32, hi32, Sym.eval, h]

/-- **A leaf that writes the result alone.** -/
theorem res_off (hL : Layout c) (hg : BaseG c (itOf c) g) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hAe : A = sc i regs words (ret := ret)) (hso : Sofar c σ lv tb st.data.dmem) (hP : PoolAt c σ tb lv st.data.dmem)
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hw : writesWithin S [(1, 0, 104)] = true) :
    Sofar c σ lv tb st1.data.dmem ∧ PoolAt c σ tb lv st1.data.dmem ∧ Kept st.data.dmem st1.data.dmem ∧
      ∀ p, ¬ InRange c.res 104 p → st1.data.dmem.get? p = st.data.dmem.get? p := by
  have h1 : (A.regions g)[1]? = some (c.res, 104) := by rw [sc_reg0 hg hAe]; rfl
  have hn : NoWrap c.res 104 := hL.noWrap (c.res, 104) (by simp [baseRegions])
  have hin : ∀ p, InLim (A.envAt c.k g st.data) [(1, 0, 104)] p → InRange c.res 104 p := fun p ⟨q, hq, b, sz, hb', h2, h3⟩ ↦ by
    rw [List.mem_singleton.mp hq] at hb' h2 h3
    cases h1.symm.trans hb'
    exact (ProverX64V3Clmul.Runtime.inRange_iff hn).mpr ⟨h2, h3⟩
  have hW : ∀ p, InLim (A.envAt c.k g st.data) [(1, 0, 104)] p → Wable c lv p := fun p hp ↦
    .inr ⟨(c.res, walkResBytes), List.mem_append_left _ List.mem_cons_self, hin p hp⟩
  have hsoL := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hso' := hso.write hW hsoL hk
  have hout : ∀ p, ¬ InRange c.res 104 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hsoL p fun h ↦ hp (hin p h)
  have hfr : ∀ i < 8, st1.data.dmem.get? (c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h0 : (c.R - 8#64, 2456) ∈ baseRegions c := List.mem_cons_self
    exact off_res hL hout (Merge.apart_comm (hL.apart 0 1 (c.R - 8#64, 2456) (c.res, 104) (by decide) (by decide)
      rfl rfl)) (hL.noWrap _ h0) _ (word64_in c.R hi)
  exact ⟨hso', hP.write hL hso hso' hW (fun p hp ↦ hL.res_mem (hin p hp)) hsoL hk (hP.inTask.of_agree hfr), hk, hout⟩

/-- **No own block left**: the leaf to the epilogue (4843). -/
theorem ErrS.atRet [LanesPin] (hL : Layout c) (h : ErrS c e eb bl [] tb σ A g st) {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hAe : A = sc i regs words (ret := ret)) (hrun : c.Run' c.x0 (.error e)) (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hme : S.mem = []) (hsp : S.reg .rsp = some (.ptr 0 8)) (hpc : st1.pc = Host.addrOf (c.k + 4843)) : AtRetPin c st1 := by
  have hb := base_of_at2 h.at2 hAe hL h.df h.sofar
  obtain ⟨hd, hb3⟩ := quiet_leaf h.at2 (sc_at h.at2 hAe).2 hb hm hme hsp hpc
  obtain ⟨hm, y, hk, n, hM, hV, hbl, -⟩ := h.err.mem
  exact ⟨⟨σ, bl, eb, tb, ⟨hb3, h.disj, .error e, hrun, hd ▸ h.err.err, hd ▸ h.err.is, hd ▸ h.err.run, hm, y, hk, n,
    hd ▸ hM, hd ▸ hV, hbl⟩, hd ▸ h.pool⟩, fun hL _ ↦ hd ▸ h.err.lanes hL⟩

/-- **The way out after an error**, from 4821: iteration 1's cursors given back, to the epilogue. -/
theorem err_4821 [LanesPin] (G : Lib c) {N : Nat} (hN : 0 < N) (h64 : (g 64).toNat = N) (hrun : c.Run' c.x0 (.error e))
    (h : ErrS c e eb bl [(g 65, 8 * N)] tb σ ce1 g st) : Eventually (step1 Host.exe) (AtRetPin c) st := by
  obtain ⟨-, hS, -, -, ⟨hw, hrsp, hrdi, hok, hcv⟩, hme, hsp2⟩ := t0_leaves
  have hA := At2.withRet h.at2 hS 4827
  have h' : ErrS c e eb bl [(g 65, 8 * N)] tb σ (ce1.withRet 4827) g st := { h with at2 := hA }
  have hnz : ∀ {x : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 64) (.var 64)) (.lit 0)).eval
      ((ce1.withRet 4827).envAt c.k g st.data) = x → x = true → False := fun hc hx ↦ by
    have h0 := (Merge.cond_nz (E := (ce1.withRet 4827).envAt c.k g st.data) hc).2 hx
    have h1 : g 64 = 0#64 := h0
    rw [h1] at h64
    exact absurd h64.symm (Nat.pos_iff_ne_zero.mp hN)
  refine At2.walkRetB G.placed h.at2 hS wT1 4827 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ (hnz hc.1 rfl).elim, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  refine (h'.free G (sc_reg0 h.baseG (i := 4821) (regs := [(.r14, .var 64)]) (words := w3W) (ret := 4827) rfl) (B := ce2) (i' := 4827)
    (regs' := []) (words' := []) (ret' := 0) rfl hm1 hrsp hw limR_fr.1 limR_fr.2 hpc1 (hm1.regs .rdi _ hrdi) hok hcv).bindR
      fun st2 ⟨σ2, h2⟩ ↦ ?_
  refine At2.walkB G.placed h2.at2 wT2 ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  exact .done _ (h2.atRet G.layout (i := 4827) (regs := []) (words := []) (ret := 0) rfl hrun hm3 hme hsp2 hpc3)

/-- **From the error's copy** (4816): `frame1` given back, then the cursors. -/
theorem err_4816 [LanesPin] (G : Lib c) {N : Nat} (hN : 0 < N) (h64 : (g 64).toNat = N) (hrun : c.Run' c.x0 (.error e)) {fb : List Region}
    (hF : Pred.FlagG fb g) (h : ErrS c e eb bl (fb ++ [(g 65, 8 * N)]) tb σ ce0 g st) :
    Eventually (step1 Host.exe) (AtRetPin c) st := by
  obtain ⟨hS, -, ⟨hw0, hok0, hcv0⟩, ⟨hw, hrsp, hrdi, hok, hcv⟩, -⟩ := t0_leaves
  have hA := At2.withRet h.at2 hS 4821
  have hreg := sc_reg0 h.baseG (i := 4816) (regs := [(.r14, .var 64)]) (words := w3W) (ret := 4821) (A := ce0.withRet 4821) rfl
  refine At2.walkRetB G.placed h.at2 hS wT0 4821 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · have hf := (Pred.flag_ev (E := (ce0.withRet 4821).envAt c.k g st.data) hc.1).2 rfl
    obtain rfl : fb = [] := (hF.resolve_left fun h' ↦ hf h'.1).2
    have hl := Prep.leaf_of hA (by rw [hreg]; rfl) h.sofar hm1 hw0 (fun _ hq ↦ absurd hq List.not_mem_nil)
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hA.wf (writes_nil hw0)
    obtain ⟨hB, -⟩ := sc_next G.layout h.baseG (B := ce1) rfl hA hm1 (σs := []) (lim := [])
      (fun _ hq ↦ absurd hq List.not_mem_nil) hok0 hcv0 hpc1 (P' := fun _ _ ↦ True) trivial
    exact err_4821 G hN h64 hrun ⟨hB, h.baseG, hm1.df.trans h.df, hl.sofar, h.disj, hdm ▸ h.pool, hdm ▸ h.err⟩
  · have hf := mt (Pred.flag_ev (E := (ce0.withRet 4821).envAt c.k g st.data) hc.1).1 nofun
    obtain ⟨-, b, rfl, h90⟩ := hF.resolve_right fun h' ↦ hf h'.1
    have h' : ErrS c e eb bl (b :: [(g 65, 8 * N)]) tb σ (ce0.withRet 4821) g st := { h with at2 := hA }
    exact (h'.free G hreg (B := ce1) (i' := 4821) (regs' := [(.r14, .var 64)]) (words' := w3W) (ret' := 0) rfl hm1 hrsp hw
      limR_fr.1 limR_fr.2 hpc1 ((hm1.regs .rdi _ hrdi).trans h90) hok hcv).bindR fun st2 ⟨σ2, h2⟩ ↦
        err_4821 G hN h64 hrun h2

/-- A pass that the tests end has no dispatch. -/
theorem NoReady.of_exit {s y : WalkState GPow} {o : ProverAsm.Model.Segments.Outcome (WalkState GPow) ExecError}
    (h1 : Walk (execInterp c.plan) .first s (.ok (true, y))) (h : prep (execDriver (T := GPow) c.plan) c.threads y (.exit o)) :
    NoReady c s := fun _ _ _ _ hw hr ↦ by
  cases h1.det hw
  cases ProverAsm.Model.Segments.prep_det h hr

/-- A pass that the tests end, but not with `.cont`, ends the run. -/
theorem PassEnds.of_exit {s y : WalkState GPow} {o : ProverAsm.Model.Segments.Outcome (WalkState GPow) ExecError}
    (h1 : Walk (execInterp c.plan) .first s (.ok (true, y))) (h : prep (execDriver (T := GPow) c.plan) c.threads y (.exit o)) (ho : ∀ w, o ≠ .cont w) :
    PassEnds c s := ⟨.of_exit h1 h, .of_body h1 (body_of_exit h) ho⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
