module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkErr
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoNone
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoRet
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksT

/-!
# `segments::run`'s serial part (x86-64): the return of the walk to iteration 2

`two_brk`: the program's end in that walk, to the epilogue: `frame1` and iteration 1's cursors given back. `two_back`: from 373 to
iteration 2's cursors (549, `two_ret`), or to the epilogue on an error or the program's end.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Model.Execute (WalkState Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops Walk execInterp execDriver prep walk_walk)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld)

public section

/-- The leaves to the program's end and to `malloc`. -/
theorem t3_leaves : (edgeOk2 [] (w3.withRet 4833) ce3 13 wT3.S1 [] = true ∧
      ((w3.withRet 4833).dirty ++ []).all (covered [] [] (w3.withRet 4833) ce3) = true) ∧
    (wT3.S2.reg .rsp = some (.ptr 0 0) ∧ wT3.S2.reg .rdi = some (.var 90) ∧
      callOk2 [] [] [] (w3.withRet 4833) ce3 13 wT3.S2 limR [] [] = true ∧
      ((w3.withRet 4833).dirty ++ limR).all (covered [] [] (w3.withRet 4833) ce3) = true) ∧
    (wT4.S1.reg .rsp = some (.ptr 0 0) ∧ wT4.S1.reg .rdi = some (.var 65) ∧
      callOk2 [] [] [] (ce3.withRet 4839) ce4 13 wT4.S1 limR [] [] = true ∧
      ((ce3.withRet 4839).dirty ++ limR).all (covered [] [] (ce3.withRet 4839) ce4) = true) ∧ stFree none ce3.S = true := by
  decide +kernel

variable [Host] {c : Ctx} {st : MachineState} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}

/-- **`Ok(true)`** (4839) with no own block left: to the epilogue. -/
theorem held_done [LanesPin] (G : Lib c) {A : Cut2} {g : Nat → BitVec 64} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat}
    (hAe : A = sc 4839 regs words (ret := ret)) {u : WalkState GPow} {rows : List ProverAsm.Model.Trace.CountRow} {bl : List Region}
    {tb : Option GPowHdr} {σ : RtState} (h : PHeld c (itOf c) u (c.es0 ++ rows.map (·.emit)) bl [] tb σ A g st)
    (hrun : c.Run' c.x0 (.ok (some u))) (hrows : ProverAsm.Model.Segments.LoopsRows c.plan c.prog c.threads c.x0 u rows) :
    Eventually (step1 Host.exe) (AtRetPin c) st := by
  have hso := h.core.sofar
  have hP := h.core.site
  rw [List.append_nil] at hso hP
  exact done_exit G.placed G.layout h.baseG (base_of_at2 h.at2 hAe G.layout h.df hso) hP (sc_headSlots h.at2 hAe h.baseG)
    (h.core.pre G.pre G.layout) hrun hrows

/-- **The program's end in the walk to iteration 2**, from 4833: iteration 1's cursors given back, to the epilogue. -/
theorem end_4833 [LanesPin] (G : Lib c) {N : Nat} (hN : 0 < N) {g : Nat → BitVec 64} (h64 : (g 64).toNat = N) {u : WalkState GPow}
    {rows : List ProverAsm.Model.Trace.CountRow} {bl : List Region} {tb : Option GPowHdr} {σ : RtState}
    (hrun : c.Run' c.x0 (.ok (some u))) (hrows : ProverAsm.Model.Segments.LoopsRows c.plan c.prog c.threads c.x0 u rows)
    (h : PHeld c (itOf c) u (c.es0 ++ rows.map (·.emit)) bl [(g 65, 8 * N)] tb σ ce3 g st) :
    Eventually (step1 Host.exe) (AtRetPin c) st := by
  obtain ⟨-, -, ⟨hrsp, hrdi, hok, hcv⟩, hS⟩ := t3_leaves
  have h' := h.ret 4839 hS
  refine At2.walkRetB G.placed h.at2 hS wT4 4839 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · have h1 : g 64 = 0#64 := (Merge.cond_nz (E := (ce3.withRet 4839).envAt c.k g st.data) hc.1).2 rfl
    rw [h1] at h64
    exact absurd h64.symm (Nat.pos_iff_ne_zero.mp hN)
  refine (PHeld.free (L1 := []) (L2 := []) (B := ce4) G.pre G.layout G.free h' rfl hm1 hrsp limR_fr.1 limR_fr.2 hpc1
    (hm1.regs .rdi _ hrdi) rfl rfl rfl rfl rfl hok hcv).bindR fun st2 ⟨σ2, h2, _⟩ ↦ held_done G rfl h2 hrun hrows

/-- **The program's end in the walk to iteration 2** (373) to the epilogue. -/
theorem two_brk [LanesPin] (G : Lib c) {y t u : WalkState GPow} {mk : Nat} {e : BitVec 64 × Nat} {sm : Stream} {g : Nat → BitVec 64}
    {bl fb : List Region} {tb : Option GPowHdr} {σ : RtState} {d : DataMem}
    (hO : One c s y t mk e sm es' g) (hcl : t.1.Clean) (hF : F1Own c y t g fb st.data.dmem)
    (hd : Disjoint (bl ++ (fb ++ [(g 65, 8 * t.2.1.streams.size)])))
    (hA : At2 c.k c.m0 frameSize (Out c) NoH w3 (AfterWalk c (itOf c) t (c.es0 ++ it1Es c s y mk es') (.at y.2.1.pc mk 2) σ bl
      (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb limTw d) g st c.rel)
    (hw : ProverAsm.Model.Execute.walk c.plan (.at y.2.1.pc mk 2) t.2.2 t.1 t.2.1 = .ok (false, u)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtRetPin c st' ∧ PassEnds c s) st := by
  have hI := hO.it1
  have hS : stFree none w3.S = true := t3_err.2.2.2.2.2
  have h0 : (w3.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := w3) rfl).2
  obtain ⟨h103, -, h104⟩ := ret_words (a := 103) (b := 104) hA h0
    (List.mem_append_right _ (List.mem_append_right _ (by simp))) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
  obtain ⟨hr1, hr2, σ', nb, tb', hH⟩ := after_held (A := w3) rfl hA hd hw
  have htag : g 103 = BitVec.ofNat 64 18446744073709551615 := BitVec.eq_of_toNat_eq ((h103.2.symm.trans hr1.2).trans (by decide))
  have hfl' : (g 104).toNat % 256 = if false then 1 else 0 := h104.trans hr2.2
  rw [List.append_assoc] at hH
  have hH : PHeld c (itOf c) u (c.es0 ++ it2Es c s y t mk es') nb (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb' σ' w3 g st := hH
  have hwk : Walk (execInterp c.plan) (.at y.2.1.pc mk 2) t (.ok (false, u)) := by
    have := walk_walk c.plan (.at y.2.1.pc mk 2) _ t.2.2 t.1 t.2.1 le_rfl
    have hw' : ProverAsm.Model.Execute.walk c.plan (ProverAsm.Model.Segments.toExecStop (.at y.2.1.pc mk 2)) t.2.2 t.1 t.2.1 =
      .ok (false, u) := hw
    rw [hw'] at this
    exact this
  have hprep : prep (execDriver c.plan) c.threads y (.exit (.brk u)) :=
    (prep_eq (execDriver c.plan) c.threads hI.mark _).mpr
      (walkThen_ok hI.walk2 (kAt1_go (Nat.not_lt.mpr hF.small) (walkThen_brk hwk)))
  obtain ⟨rows, hr1, hr2⟩ := hO.rows.brk hcl hI.walk1 hwk hprep
  have hr1' : it2Es c s y t mk es' = rows.map (·.emit) := hr1
  have hrun := hO.cont _ (Loops.brk hI.walk1 (body_of_exit hprep))
  rw [hr1'] at hH
  have hH' := hH.ret 4833 hS
  have hbt : ∀ {x : Bool}, (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 104)))
      (.lit 1)) (.lit 0)).eval ((w3.withRet 4833).envAt c.k g st.data) = x → x = true := fun h ↦
    (bool_iff (E := (w3.withRet 4833).envAt c.k g st.data) hfl' h).1 rfl
  refine (At2.walkRetB G.placed hA hS wT3 4833
    ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ rfl, fun _ ↦ trivial, fun hc ↦ absurd (hbt hc.2.1) nofun, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.1), fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ absurd (hbt hc.2.1) nofun, fun _ ⟨_, hc, _⟩ ↦ absurd (hbt hc.2.1) nofun, trivial⟩).mono
    fun _ h ↦ ⟨h, .of_exit hI.walk1 hprep nofun⟩
  · obtain ⟨⟨hok, hcv⟩, -⟩ := t3_leaves
    have hf := (Pred.flag_ev (E := (w3.withRet 4833).envAt c.k g st.data) hc.1).2 rfl
    obtain rfl : fb = [] := (hF.flagG.resolve_left fun h' ↦ hf h'.1).2
    exact end_4833 G hI.pos hI.count hrun hr2
      (hH'.plain (B := ce3) G.pre G.layout rfl hm1 rfl rfl rfl hpc1 (fun _ hq ↦ absurd hq List.not_mem_nil) rfl hok hcv).1
  · obtain ⟨-, ⟨hrsp, hrdi, hok, hcv⟩, -⟩ := t3_leaves
    have hf := mt (Pred.flag_ev (E := (w3.withRet 4833).envAt c.k g st.data) hc.1).1 nofun
    obtain ⟨-, rfl⟩ := (hF.flag.resolve_left fun h' ↦ hf h'.2.1).2
    exact (PHeld.free (L1 := []) (L2 := [(g 65, 8 * t.2.1.streams.size)]) (B := ce3) G.pre G.layout G.free hH' rfl hm1 hrsp
      limR_fr.1 limR_fr.2 hpc1 (hm1.regs .rdi _ hrdi) rfl rfl rfl rfl rfl hok hcv).bindR fun st2 ⟨σ2, h2, _⟩ ↦
        end_4833 G hI.pos hI.count hrun hr2 h2

/-- **From the return of the walk to iteration 2** (373) to its cursors in a block (549), or to the epilogue. -/
theorem two_back [LanesPin] (G : Lib c) (h : Two373 c s es' st) :
    Eventually (step1 Host.exe) (fun st' ↦ Two549 c s es' st' ∨ (AtRetPin c st' ∧ PassEnds c s) ∨ AllocAbort st') st := by
  obtain ⟨y, t, mk, e, sm, g, bl, tb, σ, fb, d, hO, -, hcl, hF, hd, hA⟩ := h
  cases hw : ProverAsm.Model.Execute.walk c.plan (.at y.2.1.pc mk 2) t.2.2 t.1 t.2.1 with
  | error err => exact (two_err G hO hF.flagG hF.small hd hA hw).mono fun _ h ↦ .inr (.inl h)
  | ok r =>
    obtain ⟨b, u⟩ := r
    cases b with
    | false => exact (two_brk G hO hcl hF hd hA hw).mono fun _ h ↦ .inr (.inl h)
    | true => exact (two_ret G hO hcl hF hd hA hw).mono fun _ h ↦ h.imp_right .inr

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
