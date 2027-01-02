module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.ExitWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Iter
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Again
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.DropVec
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsEnd
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoEnd
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.ExitWalks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the ways out of the checked iterations

- `AwR.error`: the walk to iteration `k` gave an error (4858): the error copied, the prediction and `frame1` given back, the epilogue;
- `AwR.done`: the program ended in that walk (4894): the prediction and `frame1` given back, `Ok(true)`, the epilogue;
- `AwI.dropped`: an iteration not as predicted, or an access that a segment would not see (1545): the prediction dropped, the loop's head.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState walkEmits ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg toExecStop LoopsRows)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld)
open ProverX64V3Clmul.Execute.WalkMem (LanesPin)

@[expose] public section

/-- **The prediction's `Vec`s in the ghosts.** -/
structure Own6 (hc hd ha : VecHdr) (g : Nat → BitVec 64) : Prop where
  g207 : g 207 = hc.cap
  g208 : g 208 = hc.ptr
  g211 : g 211 = hd.cap
  g212 : g 212 = hd.ptr
  g214 : g 214 = ha.cap
  g215 : g 215 = ha.ptr

end

public section

/-- The walk's return: the leaf of an error, the leaf of the program's end. -/
theorem aw_exits : (wAw.S0.mem = [] ∧ wAw.S0.reg .rsp = some (.ptr 0 8) ∧ wAw.S0.reg .rcx = some (.var 221) ∧
      wAw.S0.reg .rax = some (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 222)))) ∧
    edgeOk2 [] (aw.withRet 0) h0 13 wAw.S1 Pred.limA = true ∧
    ((aw.withRet 0).dirty ++ Pred.limA).all (covered [] [] (aw.withRet 0) h0) = true := by
  decide +kernel

/-- The error's copy. -/
theorem xe_leaf : ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.copiesAt' wXE.S0.mem 1 0 104 1032 = true ∧
    writesWithin wXE.S0 [(1, 0, 104)] = true ∧ edgeOk2 [] ceX cx0 13 wXE.S0 [(1, 0, 104)] = true ∧
    (ceX.dirty ++ [(1, 0, 104)]).all (covered [] [] ceX cx0) = true := by
  decide +kernel

/-- The prediction's drops after an error. -/
theorem e_drops : dropOk cx0 e1 208 wX0.S0 wX0.S1 [] limR = true ∧ dropOk e1 e2 212 wE1.S0 wE1.S1 [] limR = true ∧
    dropOk e2 e3 215 wE2.S0 wE2.S1 [] limR = true := by
  decide +kernel

/-- `frame1`'s drop after an error. -/
theorem e_last : stFree none e3.S = true ∧ (wE3.S0.mem = [] ∧ wE3.S0.reg .rsp = some (.ptr 0 8)) ∧
    (writesWithin wE3.S1 limR = true ∧ wE3.S1.reg .rsp = some (.ptr 0 0) ∧ wE3.S1.reg .rdi = some (.var 206) ∧
      callOk2 [] [] [] (e3.withRet 4893) e4 13 wE3.S1 limR [] [] = true ∧
      ((e3.withRet 4893).dirty ++ limR ++ []).all (covered [] (exOf [] []) (e3.withRet 4893) e4) = true) ∧
    wE4.S0.mem = [] ∧ wE4.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The prediction's drops at the program's end. -/
theorem h_drops : dropOk h0 h1 208 wH0.S0 wH0.S1 Pred.limA Pred.limA = true ∧
    dropOk h1 h2 212 wH1.S0 wH1.S1 Pred.limA Pred.limA = true ∧ dropOk h2 h3 215 wH2.S0 wH2.S1 Pred.limA Pred.limA = true := by
  decide +kernel

/-- `frame1`'s drop at the program's end. -/
theorem h_last : stFree none h3.S = true ∧ (wH3.S0.reg .rsp = some (.ptr 0 0) ∧ wH3.S0.reg .rdi = some (.var 206) ∧
      callOk2 [] [] [] (h3.withRet 4839) h4 13 wH3.S0 Pred.limA [] [] = true ∧
      ((h3.withRet 4839).dirty ++ Pred.limA).all (covered [] [] (h3.withRet 4839) h4) = true) ∧
    edgeOk2 [] (h3.withRet 4839) h4 13 wH3.S1 Pred.limA = true ∧
    ((h3.withRet 4839).dirty ++ Pred.limA).all (covered [] [] (h3.withRet 4839) h4) = true := by
  decide +kernel

/-- The words the part's templates keep depend on the ghosts alone. -/
theorem chkW_ev [Host] {E E' : Env} (h : E.vars = E'.vars) : ∀ w ∈ chkW, w.v.eval E = w.v.eval E' := by
  have hv : ∀ w ∈ chkW, ∃ j, w.v = .var j := by
    have : ∀ w ∈ chkW, (match w.v with | .var _ => true | _ => false) = true := by decide
    intro w hw
    have h1 := this w hw
    revert h1
    cases w.v <;> first | exact fun _ ↦ ⟨_, rfl⟩ | exact nofun
  intro w hw
  obtain ⟨j, hj⟩ := hv w hw
  rw [hj]
  exact congrFun h j

/-- The test of a byte. -/
theorem byte_ev [Host] {E : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var j)) (.lit 0)).eval E = b) : (E.vars j).toNat % 256 = 0 ↔ b = true := by
  have h1 := Pred.flag_ev (E := { E with vars := fun _ ↦ E.vars j }) (b := !b) (by rw [← h]; rfl)
  have h1 : (E.vars j).toNat % 256 ≠ 0 ↔ (!b) = true := h1
  cases b <;> simp_all

variable [Host] {c : Ctx} {p : Prediction Arg} {n k : Nat} {hc hd ha : VecHdr} {fb : List Region} {u w : WalkState GPow}
  {es es' : List ProverAsm.Model.Trace.Emit} {g : Nat → BitVec 64} {st : MachineState} {X : Px a2Fx}

omit [Host] in
/-- The function's blocks in the drops' order. -/
theorem chkOwn_eq : chkOwn hc hd ha fb = hc.block 8 ++ (hd.block 8 ++ (ha.block 48 ++ fb)) := by
  simp only [chkOwn, List.append_assoc]

/-- The prediction's headers' ghosts at the walk's return. -/
theorem AwR.own6 [LanesPin] (h : AwR c p n hc hd ha fb k u es g st) : Own6 hc hd ha g := by
  obtain ⟨-, -, ⟨bl, σ, tb, d, -, hA⟩, p1, p2⟩ := h
  have hR : aw.regions g = baseRegions c := (hA.p.1.regions 1134 _ _ [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)
  have hfr : ∀ {o j v : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ aw.words → WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      (g j).toNat = v := fun {o j v} hw hv ↦ by
    have h := word_at hA hw (b := c.R - 8#64) (N := 2456) (by rw [hR]; rfl)
    rw [Merge.frame_add] at h
    exact h.2.symm.trans hv.2
  have hcv := p1.cursors
  have hdv := p1.dcurs
  have hav := p2.hdr
  refine ⟨BitVec.eq_of_toNat_eq (hfr (o := 328) (by decide) hcv.1), BitVec.eq_of_toNat_eq (hfr (o := 336) (by decide) ?_),
    BitVec.eq_of_toNat_eq (hfr (o := 360) (by decide) ?_), BitVec.eq_of_toNat_eq (hfr (o := 368) (by decide) ?_),
    BitVec.eq_of_toNat_eq (hfr (o := 384) (by decide) hav.1), BitVec.eq_of_toNat_eq (hfr (o := 392) (by decide) ?_)⟩
  · have := hcv.2.1
    rwa [BitVec.add_assoc] at this
  · have := hdv.1
    rwa [BitVec.add_assoc] at this
  · have := hdv.2.1
    rwa [BitVec.add_assoc, BitVec.add_assoc] at this
  · have := hav.2.1
    rwa [BitVec.add_assoc] at this

omit [Host] in
theorem aw_words : (⟨0, 1032, 8, .var 221⟩ : Write) ∈ aw.words ∧ (⟨0, 1040, 8, .var 222⟩ : Write) ∈ aw.words ∧ ∀ w ∈ chkW, w ∈ aw.words :=
  ⟨by decide, by decide, fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)⟩

/-- **An error of the walk to iteration `k`** (1134) to the epilogue. -/
theorem AwR.error [LanesPin] (G : Lib c) (h : AwR c p n hc hd ha fb k u es g st) {e : ExecError}
    (hw : ProverAsm.Model.Execute.walk c.plan (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 = .error e) (hrun : c.Run' c.x0 (.error e)) :
    Eventually (step1 Host.exe) (AtRetPin c) st := by
  have O := h.own6
  obtain ⟨hG, -, ⟨bl, σ, tb, d, hdj, hA⟩, -, -⟩ := h
  obtain ⟨wa, wb, hWA⟩ := aw_words
  obtain ⟨⟨hme, hsp, hcx, hax⟩, -⟩ := aw_exits
  have h0 : (aw.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := aw) rfl).2
  obtain ⟨-, m1, σ', nb, tb', -, hW, -⟩ := hA.p
  have htag := ret_tag hW (ret_words (a := 221) (b := 222) hA h0 wa wb).1
  rw [hw] at htag
  refine At2.walkRetB G.placed hA free_Aw wAw 0 ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ absurd (tag_eq hc.2.2.1) htag,
      trivial⟩
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.1) htag, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag,
      fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag, trivial⟩
  obtain ⟨σ2, eb', bl', tb2, hE⟩ := err_enter G.layout (A := aw.withRet 0) (E := ceX) (iE := 4858) (rr := []) (W := chkW) (a := 221) (b := 222)
    rfl rfl (At2.withRet hA free_Aw 0) hw hdj wa wb hWA (fun _ _ ↦ chkW_ev) (fun _ hq ↦ absurd hq List.not_mem_nil) hm1 hme hsp hcx hax hpc1
  refine At2.walkB G.placed hE.at2 wXE ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨hcp, hwr, hok, hcv⟩ := xe_leaf
  have hS := hE.copied G.layout (B := cx0) rfl rfl hm2 hcp hwr hok hcv hpc2
  rw [chkOwn_eq] at hS
  obtain ⟨d1, d2, d3⟩ := e_drops
  refine (hS.dropVec G (B := e1) wX0 O.g207 O.g208 rfl rfl d1).bind fun _ ⟨_, hS⟩ ↦ ?_
  refine (hS.dropVec G (B := e2) wE1 O.g211 O.g212 rfl rfl d2).bind fun _ ⟨_, hS⟩ ↦ ?_
  refine (hS.dropVec G (B := e3) wE2 O.g214 O.g215 rfl rfl d3).bind fun st5 ⟨σ5, hS⟩ ↦ ?_
  obtain ⟨hf, ⟨m0, r0⟩, ⟨hw1, hrsp, hrdi, hok1, hcv1⟩, m2, r2⟩ := e_last
  have hS' : ErrS c e eb' bl' fb tb2 σ5 (e3.withRet 4893) g st5 := { hS with at2 := At2.withRet hS.at2 hf 4893 }
  refine At2.walkRetB G.placed hS.at2 hf wE3 4893 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st6 ⟨hm6, hc6, hpc6⟩ ↦ ?_, fun st6 ⟨hm6, hc6, hpc6⟩ ↦ ?_, trivial⟩
  · have hne : (g 205).toNat % 256 ≠ 0 := fun h0 ↦
      absurd ((byte_ev (E := (e3.withRet 4893).envAt c.k g st5.data) (not_iff_b hc6.1)).1 h0) (by decide)
    obtain rfl := hG.flag1 hne
    exact .done _ (hS'.atRet G.layout (i := 4887) rfl hrun hm6 m0 r0 hpc6)
  · obtain ⟨b, rfl, h206⟩ := hG.flag0 ((byte_ev (E := (e3.withRet 4893).envAt c.k g st5.data) (not_iff_b hc6.1)).2 rfl)
    refine (hS'.free G (sc_reg0 hS.baseG (A := e3.withRet 4893) rfl) (B := e4) (i' := 4893) rfl hm6 hrsp hw1 limR_fr.1 limR_fr.2 hpc6
      ((hm6.regs .rdi _ hrdi).trans h206) hok1 hcv1).bindR fun st7 ⟨σ7, h7⟩ ↦ ?_
    refine At2.walkB G.placed h7.at2 wE4 ⟨trivial, trivial⟩ ⟨fun st8 ⟨hm8, _, hpc8⟩ ↦ ?_, trivial⟩
    exact .done _ (h7.atRet G.layout (i := 4893) rfl hrun hm8 m2 r2 hpc8)

/-- **The program's end in the walk to iteration `k`** (1134) to the epilogue. -/
theorem AwR.done [LanesPin] (G : Lib c) (h : AwR c p n hc hd ha fb k u (c.es0 ++ es') g st)
    (hw : ProverAsm.Model.Execute.walk c.plan (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 = .ok (false, w))
    {rows : List ProverAsm.Model.Trace.CountRow} (hr : es' ++ walkEmits c.plan c.prog (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 = rows.map (·.emit))
    (hrun : c.Run' c.x0 (.ok (some w))) (hrows : LoopsRows c.plan c.prog c.threads c.x0 w rows) :
    Eventually (step1 Host.exe) (AtRetPin c) st := by
  have O := h.own6
  obtain ⟨hG, -, ⟨bl, σ, tb, d, hdj, hA⟩, -, -⟩ := h
  obtain ⟨wa, wb, -⟩ := aw_words
  have h0 : (aw.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := aw) rfl).2
  obtain ⟨h221, -, h222⟩ := ret_words (a := 221) (b := 222) hA h0 wa wb
  obtain ⟨hr1, hr2, σ', nb, tb', hH⟩ := after_held (A := aw) rfl hA hdj hw
  have htag : g 221 = BitVec.ofNat 64 18446744073709551615 := BitVec.eq_of_toNat_eq ((h221.2.symm.trans hr1.2).trans (by decide))
  have hfl : (g 222).toNat % 256 = if false then 1 else 0 := h222.trans hr2.2
  rw [List.append_assoc, hr, chkOwn_eq] at hH
  have hbt : ∀ {x : Bool}, (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 222)))
      (.lit 1)) (.lit 0)).eval ((aw.withRet 0).envAt c.k g st.data) = x → x = true := fun h ↦
    (bool_iff (E := (aw.withRet 0).envAt c.k g st.data) hfl h).1 rfl
  obtain ⟨-, hok, hcv⟩ := aw_exits
  refine At2.walkRetB G.placed hA free_Aw wAw 0 ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ absurd (hbt hc.2.1) nofun, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.1), fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (hbt hc.2.1) nofun,
      fun _ ⟨_, hc, _⟩ ↦ absurd (hbt hc.2.1) nofun, trivial⟩
  have hP := ((hH.ret 0 free_Aw).plain (B := A2.h0) G.pre G.layout rfl hm1 rfl rfl rfl hpc1 Pred.limA_fr Pred.limA_64 hok hcv).1
  obtain ⟨d1, d2, d3⟩ := h_drops
  refine (PHeld.dropVec G (B := h1) hP wH0 O.g207 O.g208 rfl rfl rfl rfl d1).bind fun _ ⟨_, hP⟩ ↦ ?_
  refine (PHeld.dropVec G (B := h2) hP wH1 O.g211 O.g212 rfl rfl rfl rfl d2).bind fun _ ⟨_, hP⟩ ↦ ?_
  refine (PHeld.dropVec G (B := h3) hP wH2 O.g214 O.g215 rfl rfl rfl rfl d3).bind fun st5 ⟨σ5, hP⟩ ↦ ?_
  obtain ⟨hf, ⟨hrsp, hrdi, hok1, hcv1⟩, hok2, hcv2⟩ := h_last
  have hP' := hP.ret 4839 hf
  refine At2.walkRetB G.placed hP.at2 hf wH3 4839 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
    ⟨fun st6 ⟨hm6, hc6, hpc6⟩ ↦ ?_, fun st6 ⟨hm6, hc6, hpc6⟩ ↦ ?_, trivial⟩
  · obtain ⟨b, rfl, h206⟩ := hG.flag0 ((byte_ev (E := (h3.withRet 4839).envAt c.k g st5.data) hc6.1).2 rfl)
    exact (PHeld.free (L1 := []) (L2 := []) (x := b.1) (n := b.2) (B := h4) G.pre G.layout G.free hP' rfl hm6 hrsp Pred.limA_fr Pred.limA_64 hpc6
      ((hm6.regs .rdi _ hrdi).trans h206) rfl rfl rfl rfl rfl hok1 hcv1).bindR fun st7 ⟨σ7, h7, _⟩ ↦ held_done G rfl h7 hrun hrows
  · have hne : (g 205).toNat % 256 ≠ 0 := fun h0 ↦
      absurd ((byte_ev (E := (h3.withRet 4839).envAt c.k g st5.data) hc6.1).1 h0) nofun
    obtain rfl := hG.flag1 hne
    exact held_done G rfl (hP'.plain (B := h4) G.pre G.layout rfl hm6 rfl rfl rfl hpc6 Pred.limA_fr Pred.limA_64 hok2 hcv2).1 hrun hrows

/-- **The prediction dropped** (1545): `continue 'loops` from `w`, the loop's head next. -/
theorem AwI.dropped (G : Lib X.c) {g1 : Nat → BitVec 64} {st1 : MachineState} (H : AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es') g st)
    (hcont : Cont X.c w) (hE : ContE X.c w es') (hA : X.At dp [] (fun _ _ ↦ True) g1 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ bl σ tb, Head X.c w es' bl σ tb st') st1 := by
  have hX := H.ok
  obtain ⟨hgs, hdf, ⟨σ, hS⟩, -⟩ := hA.p
  have hgk : ∀ j < 220, g1 j = X.g0 j := fun j hj ↦ hgs j (decide_eq_true (.inl (by omega)))
  have hG := H.gs.congr hgk
  have hit := (sc_headSlots hA (C := dp) rfl hG.base).inTask
  have hC : PCore X.c w (X.c.es0 ++ es') X.bl (chkOwn hc hd ha fb) X.tb σ st1.data.dmem := H.own ▸ H.core.since G hS hit
  have b2 := predW_bytes hA (i' := 1545) (ret' := 0) (vregs' := []) rfl (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ h)))
  obtain ⟨p1, p2⟩ := pred_move H.pred.pred H.pred.args (predW_agree H.pred.words b2 fun i hi ↦ hgk _ (by omega))
    fun q ⟨b, hb, hin⟩ ↦ hS.eq (lv_safe hX.sofar ⟨b, List.mem_append_right _ (H.own.symm ▸ hb), hin⟩)
  have hRg : (dp.regions g1)[0]? = some (X.c.R - 8#64, 2456) := by
    rw [show dp.regions g1 = baseRegions X.c from (hG.base.regions 1545 _ _ [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)]
    rfl
  have hD : DropPred X.c w es' X.bl (chkOwn hc hd ha fb) σ X.tb st1 := {
    base := base_of_at2 hA (C := dp) rfl G.layout hdf hC.sofar
    cont := hcont
    pre := hC.pre G.pre G.layout
    slots := ⟨_, sc_headSlots hA (C := dp) rfl hG.base⟩
    pred := by
      refine ⟨p, hc, hd, ha, fb, p1, p2, rfl, (g1 205).toNat % 256, ?_, fun e ↦ ?_, fun e ↦ hG.flag1 e⟩
      · have h := sc_known hA (w := ⟨0, 15, 1, .var 205⟩) (by decide) (j := 0) (by decide)
        rw [show (dp.envAt X.c.k g1 st1.data).base 0 = X.c.R - 8#64 from Env.base_eq (n := 2456) hRg] at h
        refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
        obtain rfl : i = 0 := by omega
        have e : X.c.R + 7#64 + BitVec.ofNat 64 0 = X.c.R - 8#64 + BitVec.ofNat 64 (15 + 0) := by
          rw [Merge.frame_add X.c 7]
          exact BitVec.add_zero _
        rw [e, h, ProverX64V3Clmul.Hints.byteOf_eq']
        congr 1
        rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
        exact UInt8.toNat_inj.mp (by simp [show Sym.eval (dp.envAt X.c.k g1 st1.data) (.var 205) = g1 205 from rfl])
      · obtain ⟨y, h1, h2⟩ := hG.flag0 e
        refine ⟨y, h1, ?_⟩
        have h := word_at hA (r := 0) (o := 48 + 8) (j := 206) (by decide) hRg
        rwa [Merge.frame_add, h2] at h
    ownLive := fun b hb ↦ ⟨hC.sofar.live_of_lv (List.mem_append_right _ hb), hC.pos (List.mem_append_right _ hb)⟩
    ownApart := hC.apart }
  refine (Pred.drop_pred G.placed G.pre G.layout G.free hD hE hC.site).bind fun st2 ⟨σ2, fb2, hAg, hP⟩ ↦ ?_
  exact (again G.placed G.pre G.layout G.free hAg hP).mono fun _ ⟨σ3, h⟩ ↦ ⟨_, σ3, _, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
