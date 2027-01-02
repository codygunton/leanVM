module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoErr
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksT

/-!
# `segments::run`'s serial part (x86-64): from an error of a walk to the error in the result

A walk that returns an error after the function has blocks of its own: `err_enter` goes to the template `E` of the copy (`ErrW`: the error in the
frame), `ErrW.copied` over the copy's leaf (`ErrS`: the error in the result). `two_err`: the walk to iteration 2.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt Disjoint)
open ProverAsm.Model.Execute (WalkState Stream ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops Walk execInterp execDriver prep walk_walk)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **The walk's error `e` in the frame**, at the template `E`: its strings' blocks `eb`, the objects' blocks `bl`, the function's `own`. -/
structure ErrW [Host] [LanesPin] (c : Ctx) (e : ExecError) (eb bl own : List Region) (tb : Option GPowHdr) (σ : RtState) (E : Cut2)
    (g : Nat → BitVec 64) (st : MachineState) : Prop where
  at2 : At2 c.k c.m0 frameSize (Out c) NoH E (fun _ _ ↦ True) g st c.rel
  baseG : BaseG c (itOf c) g
  df : st.data.df = false
  sofar : Sofar c σ (own ++ (bl ++ eb)) tb st.data.dmem
  disj : Disjoint (own ++ (bl ++ eb))
  pool : PoolAt c σ tb (own ++ (bl ++ eb)) st.data.dmem
  err : ErrAt st.data.dmem (c.R + 1024#64) eb
  is : ErrIs st.data.dmem (c.R + 1024#64) e
  run : RunTaken st.data.dmem c.ra
  off : GroupOff c (bl ++ eb) st.data.dmem
  group : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
    ∀ q, InRange ctrl 16 q → Safe c σ st.data.dmem q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  mem : ∃ (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem GPow) (hk : VecHdr) (n : Nat), MemFullAt st.data.dmem c.ma hm y ∧
    VecHdrAt st.data.dmem c.la hk n ∧ bl = hm.blocks y ++ hk.block lanesBytes
  /-- With `LanesPin.on`: the steps' `Vec` has an aligned pointer, not null. -/
  lanes : LanesPin.on → LanesForm st.data.dmem c.la

end

public section

variable [Host] {c : Ctx} {e : ExecError} {eb bl own : List Region} {tb : Option GPowHdr} {σ : RtState}
  {A B E : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {d : DataMem} {S : SState}

/-- **From a walk's return without an error** (the template `A`): the objects at the state `w` where it stopped or the program ended, with the
function's own blocks; the result's words. -/
theorem after_held [LanesPin] {x w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {stop : ProverAsm.Model.Execute.Stop} {b : Bool}
    {lim : List (Nat × Nat × Nat)} {iA rA : Nat} {regsA : List (Reg64 × Sym)} {wordsA : List Write} (hAe : A = sc iA regsA wordsA (ret := rA))
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A (AfterWalk c (itOf c) x es stop σ bl own tb lim d) g st c.rel)
    (hd : Disjoint (bl ++ own)) (hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok (b, w)) :
    WordAt st.data.dmem (c.R + 1024#64) 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.R + 1024#64 + 8#64) 1 (if b then 1 else 0) ∧
      ∃ σ' nb tb', Pred.PHeld c (itOf c) w (es ++ ProverAsm.Model.Execute.walkEmits c.plan c.prog stop x.2.2 x.1 x.2.1) nb own tb' σ' A g st := by
  obtain ⟨hg, m1, σ', nb, tb', -, hW, hPm⟩ := hA.p
  have hso : Sofar c σ' (own ++ nb) tb' st.data.dmem := hW.back.after
  have hP := hW.pool hPm (sc_headSlots hA hAe hg).inTask
  have hres := hW.res
  rw [hw] at hres
  obtain ⟨h1, h2, hpre⟩ := hres
  exact ⟨h1, h2, σ', nb, tb', { hA with p := trivial }, hg, hW.df,
    Merge.Sofar.congr hso fun b ↦ List.perm_append_comm.mem_iff, disj_comm (hW.back.disj_own hd),
    hP.sub fun b hb ↦ List.perm_append_comm.mem_iff.1 hb, going_of_pre hpre⟩

/-- **From a walk's return with an error** (the template `A`) by a leaf that writes nothing, to the copy's template `E`: the registers `rr` hold
ghosts, the words `W` are `A`'s. -/
theorem err_enter [LanesPin] (hL : Layout c) {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {stop : ProverAsm.Model.Execute.Stop}
    {lim : List (Nat × Nat × Nat)} {iA rA iE a b : Nat} {regsA rr : List (Reg64 × Sym)} {wordsA W : List Write}
    (hAe : A = sc iA regsA wordsA (ret := rA)) (hEe : E = sc iE (exERegs ++ rr) W)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A (AfterWalk c (itOf c) x es stop σ bl own tb lim d) g st c.rel)
    (hw : ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .error e) (hd : Disjoint (bl ++ own))
    (ha : (⟨0, 1032, 8, .var a⟩ : Write) ∈ A.words) (hb : (⟨0, 1040, 8, .var b⟩ : Write) ∈ A.words) (hW : ∀ w ∈ W, w ∈ A.words)
    (hev : ∀ E1 E2 : Env, E1.vars = E2.vars → ∀ w ∈ W, w.v.eval E1 = w.v.eval E2) (hrr : ∀ q ∈ rr, ∃ j, q.2 = .var j ∧ S.reg q.1 = some (.var j))
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hmem : S.mem = []) (hsp : S.reg .rsp = some (.ptr 0 8))
    (hcx : S.reg .rcx = some (.var a)) (hax : S.reg .rax = some (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var b))))
    (hpc : st1.pc = Host.addrOf (c.k + iE)) : ∃ σ' eb' bl' tb', ErrW c e eb' bl' own tb' σ' E g st1 := by
  obtain ⟨hg, m1, σ', nb, tb', -, hWk, hPm⟩ := hA.p
  have hso : Sofar c σ' (own ++ nb) tb' st.data.dmem := hWk.back.after
  have hs := sc_headSlots hA hAe hg
  have hP := hWk.pool hPm hs.inTask
  have hbA := base_of_at2 hA hAe hL hWk.df hso
  have h0 : (A.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA hAe).2
  obtain ⟨hwa, hwb, -⟩ := ret_words (a := a) (b := b) hA h0 ha hb
  obtain ⟨hd1, hb1⟩ := quiet_leaf hA h0 hbA hm hmem hsp hpc
  have hres := hWk.res
  have hgrp := hWk.group e hw
  have hln := hWk.lanes
  rw [hw] at hres
  obtain ⟨bl', eb', rfl, he, hi, ht, hGo, hm', z, hk, n, hM, hV, hbl⟩ := hres
  rw [← hd1] at hs hP hwa hwb he hi ht hGo hM hV hgrp hln
  have hregE : E.regions g = baseRegions c := sc_reg0 hg (ret := 0) hEe
  have hregA : A.regions g = baseRegions c := sc_reg0 hg hAe
  have hE0 : (E.envAt c.k g st1.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (by show (E.regions g)[0]? = _; rw [hregE]; rfl)
  have la : (E.envAt c.k g st1.data).load 0 1032 8 = g a :=
    (Merge.frame_load (o := 1024) hE0 (v := (g a).toNat) hwa).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have lb : (E.envAt c.k g st1.data).load 0 1040 8 = g b :=
    (Merge.frame_load (o := 1032) hE0 (v := (g b).toNat) hwb).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hbs : ∀ r, (E.envAt c.k g st1.data).base r = (A.envAt c.k g st.data).base r := fun r ↦ by
    show (((E.regions g)[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
    rw [hregE, hregA]
  have no : ∀ {α : Type} {P : α → Prop}, ∀ q ∈ ([] : List α), P q := fun _ h ↦ absurd h List.not_mem_nil
  refine ⟨σ', eb', bl', tb', ?_, hg, hb1.df, hd1 ▸ hso, hWk.back.disj_own hd, hP, he, hi, ht, hGo, hgrp, ⟨hm', z, hk, n, hM, hV, hbl⟩, fun h ↦ (hln h).form he⟩
  refine at2_of_base hb1 hL hg hs (C := E) (regs := exERegs ++ rr) (words := W) (rs := []) (al := []) (ro := []) (born := []) (vregs := [])
    (ret := 0) (labs := []) (bnds := []) (dty := []) hEe no (fun p hp ↦ ?_) (fun w hq j hj ↦ ?_) no no no no (fun r b n hr h ↦ by
      rw [hregE, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h) trivial
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [exERegs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (hm.regs .rcx _ hcx).trans la.symm
      · refine (hm.regs .rax _ hax).trans ?_
        show _ = UnOp.apply _ _ (UnOp.apply _ _ ((E.envAt c.k g st1.data).load 0 1040 8))
        rw [lb]
        rfl
    · obtain ⟨j, h1, h2⟩ := hrr p hp
      rw [h1]
      exact hm.regs p.1 _ h2
  · have hk := sc_known hA (w := w) (hW w hq) hj
    rw [hd1, hbs, hev (E.envAt c.k g st1.data) (A.envAt c.k g st.data) rfl w hq]
    exact hk

/-- **Over the copy's leaf**: the error in the result. -/
theorem ErrW.copied [LanesPin] (hL : Layout c) (h : ErrW c e eb bl own tb σ E g st) {iE iB : Nat} {regsE regsB : List (Reg64 × Sym)} {W WB : List Write}
    (hEe : E = sc iE regsE W) (hBe : B = sc iB regsB WB) (hm2 : Match (E.envAt c.k g st.data) S st1.data)
    (hcp : ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.copiesAt' S.mem 1 0 104 1032 = true)
    (hwr : writesWithin S [(1, 0, 104)] = true) (hok : edgeOk2 [] E B 13 S [(1, 0, 104)] = true)
    (hcv : (E.dirty ++ [(1, 0, 104)]).all (covered [] [] E B) = true) (hpc : st1.pc = Host.addrOf (c.k + iB)) :
    ErrS c e eb bl own tb σ B g st1 := by
  have hg := h.baseG
  have hso1 := h.sofar
  have hregE : E.regions g = baseRegions c := sc_reg0 hg (ret := 0) hEe
  have hE0 : (E.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (by show (E.regions g)[0]? = _; rw [hregE]; rfl)
  obtain ⟨hso2, hP2, hk2, hout⟩ := res_off hL hg h.at2 (ret := 0) hEe hso1 h.pool hm2 hwr
  have hcopy : ∀ i < 104, st1.data.dmem.get? (c.res + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.R + 1024#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h := WalkMem.Match.copy_bytes' hm2 hcp (b := c.res) (sz := 104)
      (by show (E.regions g)[1]? = _; rw [hregE]; rfl) (by decide)
      (fun i hi ↦ by
        rw [hE0]
        exact h.at2.wf.mapped 0 _ _ (show (E.regions g)[0]? = some (c.R - 8#64, 2456) by rw [hregE]; rfl) (1032 + i) (by omega)) i hi
    rw [Nat.zero_add, hE0] at h
    refine h.trans (congrArg (fun a ↦ st.data.dmem.get? a) ?_)
    rw [show 1032 + i = (1024 + i) + 8 by omega, Merge.frame_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  have hra : ∀ p, InRange c.ra 288 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 4 (c.res, 104) (c.ra, 288) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.ra, 288) (by simp [baseRegions]))
  have hla : ∀ p, InRange c.la 24 p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    off_res hL hout (hL.apart 1 5 (c.res, 104) (c.la, 24) (by decide) (by decide) rfl rfl)
      (hL.noWrap (c.la, 24) (by simp [baseRegions]))
  obtain ⟨hB, -⟩ := sc_next hL hg hBe h.at2 hm2 (σs := []) (lim := [(1, 0, 104)])
    (fun _ hq ↦ absurd hq List.not_mem_nil) hok hcv hpc (P' := fun _ _ ↦ True) trivial
  have hd' : Disjoint (bl ++ eb) := (LoopEntry.disjoint_append_iff.mp h.disj).2.1
  obtain ⟨hm, z, hk, n, hM, hV, hbl⟩ := h.mem
  refine ⟨hB, hg, hm2.df.trans h.df, hso2, h.disj, hP2,
    ⟨errAt_move h.err hcopy, errIs_move h.is hcopy, runTaken_of_agree h.run hra, ⟨hm, z, hk, n, ?_,
      ProverX64V3Clmul.Hints.VecHdrAt.of_agree hV hla, hbl, fun h0 ↦ ?_⟩, fun hL ↦ (h.lanes hL).of_agree hla⟩⟩
  · exact memFull_off (lv := bl ++ eb) hL (sofar_sub hso1 fun b hb ↦ List.mem_append_right _ hb) hout h.off hM
      (fun r hr ↦ List.mem_append_left _ (hbl ▸ List.mem_append_left _ hr))
      (LoopEntry.disjoint_append_iff.mp (hbl ▸ (LoopEntry.disjoint_append_iff.mp hd').1)).1
  · obtain ⟨w1, w2⟩ := memFull_emptyWords hM h0
    obtain ⟨a1, a2, a3⟩ := h.off _ w1 w2
    have hgr := h.group _ w1 w2
    have hq0 : ∀ q, InRange hm.ctrl 16 q → st1.data.dmem.get? q = st.data.dmem.get? q :=
      off_res hL hout (Merge.apart_comm (a3 (c.res, walkResBytes) List.mem_cons_self)) a1
    refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ hq0 _ (inRange_off0 (by simpa using hi)),
      fun r hr ↦ a3 r ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    · obtain ⟨h1, h2⟩ := hgr q hq
      exact ⟨⟨⟨h1.1.1, hk2 q h1.1.2⟩, h1.2⟩, fun ⟨b, hb, hin⟩ ↦
        h2 b (hso1.live_of_lv (List.mem_append_left _ hb)) hin⟩

/-- A walk's error in the model's machine. -/
theorem walk_error {x : WalkState GPow} {stop : ProverAsm.Model.Segments.Stop}
    (hw : ProverAsm.Model.Execute.walk c.plan (ProverAsm.Model.Segments.toExecStop stop) x.2.2 x.1 x.2.1 = .error e) :
    Walk (execInterp c.plan) stop x (.error e) := by
  have := walk_walk c.plan stop _ x.2.2 x.1 x.2.1 le_rfl
  rwa [hw] at this

/-- **An error of the walk to iteration 2** (373) to the epilogue. -/
theorem two_err [LanesPin] (G : Lib c) {s y t : WalkState GPow} {mk : Nat} {ent : BitVec 64 × Nat} {sm : Stream}
    {es' es : List ProverAsm.Model.Trace.Emit} {fb : List Region} {lim : List (Nat × Nat × Nat)}
    (hO : One c s y t mk ent sm es' g) (hF : Pred.FlagG fb g) (hsm : grew y t ≤ 65536)
    (hd : Disjoint (bl ++ (fb ++ [(g 65, 8 * t.2.1.streams.size)])))
    (hA : At2 c.k c.m0 frameSize (Out c) NoH w3 (AfterWalk c (itOf c) t es (.at y.2.1.pc mk 2) σ bl
      (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb lim d) g st c.rel)
    (hw : ProverAsm.Model.Execute.walk c.plan (.at y.2.1.pc mk 2) t.2.2 t.1 t.2.1 = .error e) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRetPin c st' ∧ PassEnds c s) st := by
  have hwk : Walk (execInterp c.plan) (.at y.2.1.pc mk 2) t (.error e) := walk_error hw
  have hI := hO.it1
  have hprep : prep (execDriver c.plan) c.threads y (.exit (.err e)) :=
    (prep_eq (execDriver c.plan) c.threads hI.mark _).mpr
      (walkThen_ok hI.walk2 (kAt1_go (Nat.not_lt.mpr hsm) (walkThen_err hwk)))
  have hrun := hO.cont _ (Loops.err hI.walk1 (body_of_exit hprep))
  refine Eventually.mono ?_ fun _ h ↦ ⟨h, .of_exit hI.walk1 hprep nofun⟩
  obtain ⟨e0, esp, ecx, eax, e14, hS⟩ := t3_err
  have h0 : (w3.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := w3) rfl).2
  have ha : (⟨0, 1032, 8, .var 103⟩ : Write) ∈ w3.words := List.mem_append_right _ (List.mem_append_right _ (by simp))
  have hb : (⟨0, 1040, 8, .var 104⟩ : Write) ∈ w3.words := List.mem_append_right _ (List.mem_append_right _ (by simp))
  obtain ⟨-, m1, σ', nb, tb', -, hW, -⟩ := hA.p
  have htag := ret_tag hW (ret_words (a := 103) (b := 104) hA h0 ha hb).1
  rw [hw] at htag
  refine At2.walkRetB G.placed hA hS wT3 0
    ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun hc ↦ absurd (tag_eq hc.2.2.1) htag, fun _ ↦ trivial,
      fun hc ↦ absurd (tag_eq hc.2.2.1) htag, trivial⟩
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag,
      fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag,
      fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag, trivial⟩
  obtain ⟨σ2, eb', bl', tb2, hE⟩ := err_enter G.layout (E := ceE) (iE := 4806) (rr := [(.r14, .var 64)]) (W := w3W) (a := 103) (b := 104) rfl rfl
    (At2.withRet hA hS 0) hw hd ha hb (fun w hw ↦ List.mem_append_right _ (List.mem_append_left _ hw)) (fun _ _ ↦ w3W_ev)
    (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; exact ⟨64, rfl, e14⟩) hm1 e0 esp ecx eax hpc1
  refine At2.walkB G.placed hE.at2 wTE ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨hcp, hwr, hok, hcv⟩ := tE_leaf
  exact err_4816 G hI.pos hI.count hrun hF (hE.copied G.layout rfl rfl hm2 hcp hwr hok hcv hpc2)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
