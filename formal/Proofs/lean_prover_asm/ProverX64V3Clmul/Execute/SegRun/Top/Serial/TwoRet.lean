module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.CopyTwo
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.RetKit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoMod
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1b
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1b

/-!
# `segments::run`'s serial part (x86-64): iteration 2's cursors

`two_ret`: in a pass that dispatches, from the return of the walk to iteration 2 (373) to 549 (`Two549`), iteration 2's cursors in a
block of their own.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr Disjoint)
open ProverAsm.Model.Execute (WalkState Stream walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Prediction Arg execInterp execDriver prep walk_walk)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore PHeld)

@[expose] public section

/-- **After iteration 2's cursors** (549): the pass at `u`, `frame1` and the two iterations' cursors in blocks of their own. -/
def Two549 [Host] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t u : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64) (bl : List Region)
    (tb : Option GPowHdr) (σ : RtState) (fb : List Region), Tw c s y t u mk e sm es' g ∧ F1Own c y t g fb st.data.dmem ∧
      Fill (g 109) (curs c u) t.2.1.streams.size st.data.dmem ∧
      PHeld c (itOf c) u (c.es0 ++ it2Es c s y t mk es') bl
        ([(g 109, 8 * t.2.1.streams.size)] ++ (fb ++ [(g 65, 8 * t.2.1.streams.size)])) tb σ a2j g st

/-- What the leaf to `malloc` writes. -/
def limM2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 108, 112), (0, 136, 144), (0, 208, 216)]

end

public section

theorem t3_malloc : wW3.S5.reg .rsp = some (.ptr 0 0) ∧ wW3.S5.reg .rdi = some (.bin .mul .W64 (.var 108) (.lit 8)) ∧
    callOk2 [] [(.rax, 109)] [] (w3.withRet 392) a2m 13 wW3.S5 limM2 [] [] = true ∧
    ((w3.withRet 392).dirty ++ limM2 ++ []).all (covered [] (exOf [(.rax, 109)] []) (w3.withRet 392) a2m) = true ∧
    FrLim limM2 ∧ stFree none w3.S = true := by
  decide +kernel

/-- The test of the result's `bool`. -/
theorem bool_iff [Host] {E : Env} {j : Nat} {b x : Bool} (hv : (E.vars j).toNat % 256 = if b then 1 else 0)
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var j))) (.lit 1)) (.lit 0)).eval E = x) :
    b = false ↔ x = true := by
  subst h
  have e : (E.vars j).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1) = if b then 1 else 0 := by
    rw [show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one]
    exact hv
  show _ ↔ CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32
    (BitVec.ofNat 64 ((E.vars j).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1)))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true
  rw [e, Pred.eq_b8, Pred.b8_and, Pred.b8_zext]
  cases b <;> decide

variable [Host] {c : Ctx} {st : MachineState} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
  {σ σ' : RtState} {bl own : List Region} {tb : Option GPowHdr} {d d' : DataMem} {g : Nat → BitVec 64} {A : Cut2}

omit [Host] in
theorem disj_comm {l l' : List Region} (h : Disjoint (l ++ l')) : Disjoint (l' ++ l) :=
  ⟨fun b hb ↦ h.1 b ((List.perm_append_comm (l₁ := l) (l₂ := l')).mem_iff.2 hb),
    (List.Perm.pairwise_iff (fun h ↦ ProverX64V3Clmul.KeccakGkr.apart_symm h) List.perm_append_comm).2 h.2⟩

/-- **After a call that changes the objects the function's own blocks are apart from the objects' new ones.** -/
theorem Back.disj_own {nb : List Region} {tb' : Option GPowHdr} (hB : Back c σ σ' bl own own nb tb tb' d d')
    (hd : Disjoint (bl ++ own)) : Disjoint (own ++ nb) := by
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp hd.2
  refine ⟨fun b hb ↦ (hB.after.apart.2.2 b (hB.after.live_of_lv hb)).2.1,
    List.pairwise_append.mpr ⟨h2, (List.pairwise_append.mp hB.disj.2).1, fun b hb x hx ↦ ?_⟩⟩
  refine ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hB.after.apart.2.1 (hB.after.live_of_lv (List.mem_append_left _ hb))
    (hB.after.live_of_lv (List.mem_append_right _ hx)) fun hbx ↦ ?_
  subst hbx
  have hl := hB.before.live_of_lv (List.mem_append_right bl hb)
  have hpos := (hB.before.apart.2.2 b hl).2.2.2.2.1
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_off0 hpos
  have hs := hB.before.live_safe hl hin
  rcases hB.src b (List.mem_append_left _ hx) with h | h
  · exact not_apart_self hpos (h3 b h b hb)
  · rcases h _ hin with h | h | ⟨r, hr, hq⟩
    · exact hs.1.1 h
    · exact isSome_isNone hs.1.2 h
    · exact not_inRange_of_apart' (h3 r hr b hb) (hd.1 r (List.mem_append_left _ hr))
        (hd.1 b (List.mem_append_right _ hb)) hq hin

/-- The base regions of a template of the serial part without windows. -/
theorem sc_reg0 (hg : BaseG c (itOf c) g) {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hA : A = sc i regs words (ret := ret)) : A.regions g = baseRegions c := by
  subst hA
  exact (hg.regions i regs words [] [] [] [] [] ret [] [] []).trans (List.append_nil _)

/-- **From the return of the walk to iteration 2** (373), stopped at `u`, to its cursors in a block (549). -/
theorem two_ret [LanesPin] (G : Lib c) {y0 t u : WalkState GPow} {mk : Nat} {e : BitVec 64 × Nat} {sm : Stream} {fb : List Region}
    (hO : One c s y0 t mk e sm es' g) (hcl : t.1.Clean) (hF : F1Own c y0 t g fb st.data.dmem)
    (hd : Disjoint (bl ++ (fb ++ [(g 65, 8 * t.2.1.streams.size)])))
    (hA : At2 c.k c.m0 frameSize (Out c) NoH w3 (AfterWalk c (itOf c) t (c.es0 ++ it1Es c s y0 mk es') (.at y0.2.1.pc mk 2) σ bl
      (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb limTw d) g st c.rel)
    (hw : ProverAsm.Model.Execute.walk c.plan (.at y0.2.1.pc mk 2) t.2.2 t.1 t.2.1 = .ok (true, u)) :
    Eventually (step1 Host.exe) (fun st' ↦ Two549 c s es' st' ∨ AllocAbort st') st := by
  have hI := hO.it1
  have hwk : Walk (execInterp c.plan) (.at y0.2.1.pc mk 2) t (.ok (true, u)) := by
    have h' := walk_walk c.plan (.at y0.2.1.pc mk 2) _ t.2.2 t.1 t.2.1 le_rfl
    have hw' : ProverAsm.Model.Execute.walk c.plan (ProverAsm.Model.Segments.toExecStop (.at y0.2.1.pc mk 2)) t.2.2 t.1 t.2.1 =
      .ok (true, u) := hw
    rw [hw'] at h'
    exact h'
  have h2 : Two c y0 t u mk :=
    ⟨hwk, by simpa using congrArg Array.size (ProverAsm.Model.Segments.reaches_entries hwk.reaches)⟩
  obtain ⟨hg, m1, σ', nb, tb', -, hW, hPm⟩ := hA.p
  have hso : Sofar c σ' ((fb ++ [(g 65, 8 * t.2.1.streams.size)]) ++ nb) tb' st.data.dmem := hW.back.after
  have hP := hW.pool hPm (sc_headSlots hA (C := w3) rfl hg).inTask
  have hS : stFree none w3.S = true := t3_malloc.2.2.2.2.2
  have h0 : (w3.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := w3) rfl).2
  obtain ⟨h103, -, h104⟩ := ret_words (a := 103) (b := 104) hA h0
    (List.mem_append_right _ (List.mem_append_right _ (by simp))) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
  have htag := ret_tag hW h103
  have hres := hW.res
  rw [hw] at htag hres
  obtain ⟨-, hfl, hpre⟩ := hres
  have hfl' : (g 104).toNat % 256 = if true then 1 else 0 := h104.trans hfl.2
  rw [List.append_assoc] at hpre
  have hpre' : SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads u (c.es0 ++ it2Es c s y0 t mk es') nb tb'
      (c.virt st.data.dmem) := hpre
  have hC : PCore c u (c.es0 ++ it2Es c s y0 t mk es') nb (fb ++ [(g 65, 8 * t.2.1.streams.size)]) tb' σ' st.data.dmem :=
    ⟨Merge.Sofar.congr hso fun b ↦ List.perm_append_comm.mem_iff, disj_comm (hW.back.disj_own hd),
      hP.sub fun b hb ↦ List.perm_append_comm.mem_iff.1 hb, going_of_pre hpre'⟩
  have hsz : u.2.1.streams.size = t.2.1.streams.size := h2.size
  have h4 : (w3.envAt c.k g st.data).base 4 = c.ra :=
    Env.base_eq (n := 288) (by show (w3.regions g)[4]? = _; rw [sc_reg0 hg (A := w3) rfl]; rfl)
  have run : ∀ {j o : Nat}, (⟨4, o, 8, .var j⟩ : Write) ∈ w3.words →
      WordAt st.data.dmem (c.ra + BitVec.ofNat 64 o) 8 (g j).toNat := fun hm ↦ run_ghost hA h4 hm
  have h105 := (run (j := 105) (o := 272) (List.mem_append_right _ (List.mem_append_right _ (by simp)))).2
  have h106 := (run (j := 106) (o := 280) (List.mem_append_right _ (List.mem_append_right _ (by simp)))).2
  have h107 := (run (j := 107) (o := 8) (List.mem_append_right _ (List.mem_append_right _ (by simp)))).2
  have h108 := (run (j := 108) (o := 16) (List.mem_append_right _ (List.mem_append_right _ (by simp)))).2
  obtain ⟨w1, w2', w3', w4⟩ := run_words hpre'
  have hv := wordOf_halves st.data.dmem (c.ra + 272#64)
  rw [w1, w2'] at hv
  have hfp : (g 105).toNat / 2 ^ 32 = u.2.1.fp := by
    rw [← h105]
    have : wordOf st.data.dmem (c.ra + BitVec.ofNat 64 272) 8 = u.2.1.pc + 2 ^ 32 * u.2.1.fp := hv.1
    rw [this]
    omega
  have hnf : (g 106).toNat % 2 ^ 32 = u.2.1.nextFree := by
    rw [← h106, WalkMem.wordOf_eight_mod]
    exact w3'
  have hcnt : (g 108).toNat = t.2.1.streams.size := (h108.symm.trans w4).trans hsz
  have hcnt' : g 108 = BitVec.ofNat 64 t.2.1.streams.size := by rw [← hcnt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hT : Tw c s y0 t u mk e sm es' g := ⟨hO, h2, hcl, hF.small, hfp, hnf, hcnt'⟩
  obtain ⟨hs, w8, hle, hsb, hcu⟩ := streams_block hpre' (hsz ▸ hI.pos)
  rw [hsz] at hle hcu
  have hsp : g 107 = hs.ptr := BitVec.eq_of_toNat_eq (h107.symm.trans w8.2)
  have hbt : ∀ {x : Bool}, (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 104)))
      (.lit 1)) (.lit 0)).eval ((w3.withRet 392).envAt c.k g st.data) = x → x ≠ true := fun h hx ↦
    absurd ((bool_iff (E := (w3.withRet 392).envAt c.k g st.data) hfl' h).2 hx) nofun
  have hnz : ∀ {x : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 108) (.var 108)) (.lit 0)).eval
      ((w3.withRet 392).envAt c.k g st.data) = x → x ≠ true := fun h hx ↦ by
    have h1 : g 108 = 0#64 := (Merge.cond_nz (E := (w3.withRet 392).envAt c.k g st.data) h).2 hx
    rw [h1] at hcnt
    exact absurd hcnt (Nat.ne_of_lt hI.pos)
  obtain ⟨hrsp, hrdi, hok, hcv, hlim, -⟩ := t3_malloc
  refine At2.walkRetB G.placed hA hS wW3 392
    ⟨fun _ ↦ trivial, fun hc ↦ absurd htag (tag_ne hc.2.1), fun _ ↦ trivial, fun hc ↦ absurd rfl (hbt hc.2.1),
      fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.2.1), fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.2.1),
      fun _ ⟨_, hc, _⟩ ↦ absurd rfl (hbt hc.2.1), fun _ ⟨_, hc, _⟩ ↦ absurd rfl (hbt hc.2.1),
      fun _ ⟨_, hc, _⟩ ↦ absurd rfl (hnz hc.1), fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hrdi' : (reg st1.data .rdi).toNat = 8 * t.2.1.streams.size := by
    have e1 : reg st1.data .rdi = BinOp.apply .mul .W64 (g 108) (BitVec.ofNat 64 8) := hm1.regs .rdi _ hrdi
    rw [e1]
    exact mul8_toNat hcnt (hsz ▸ hpre'.streams_le)
  -- the block
  have hX0 := PCore.ok (fx := fun j ↦ decide (j < 109)) hC G hg (by decide)
  refine (Px.alloc hX0 (hC.at0 (it := itOf c) (Q := fun _ _ ↦ True) (At2.withRet hA hS 392) hW.df trivial) (ws0 := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) (B := a2m) rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil)
    hm1 hrsp hpc1 (σs := []) (j := 109) rfl rfl hok hcv hlim (n := 8 * t.2.1.streams.size)
    (Z := fun _ ↦ True) (fun σ1 hrt hdf' ↦ (G.malloc σ1 st1.data ⟨hrt, by rw [hrdi']; have := hI.pos; omega, hdf'⟩).mono
      fun s' ⟨p1, p2, ⟨σ2, ha⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ2, hrdi' ▸ ha⟩, trivial, p3⟩)
    (Q' := fun nb g' _ ↦ Got (g' 109) (8 * t.2.1.streams.size) nb)
    fun σ1 m2 nb hgot _ _ _ _ ej ↦ by rw [ej]; exact hgot).bindR fun st2 ⟨nb2, h2'⟩ ↦ ?_
  -- the copy
  generalize gC [] [(Reg64.rax, 109)] [] ((w3.withRet 392).envAt c.k g st.data) st2.data = g2 at h2'
  have hgot := h2'.p.2.2.2
  have hk : ∀ j, decide (j < 109) = true → g2 j = g j := h2'.p.1
  have hg2 : BaseG c (itOf c) g2 := h2'.p.1.base hX0
  have hX : (px C2Fx c (itOf c) g2 tb' nb (fb ++ [(g 65, 8 * t.2.1.streams.size)]) σ' st.data.dmem).Ok :=
    PCore.ok hC G hg2 (by decide)
  have hnb : g2 109 ≠ 0#64 → nb2 ++ [] = [(g2 109, 8 * t.2.1.streams.size)] := fun h0 ↦ by
    rw [List.append_nil]
    exact hgot.elim (fun h ↦ absurd h.1 h0) (·.2)
  refine Cps.copy_walk (N := t.2.1.streams.size) (sp := hs.ptr) (v := curs c u) C2_ok hX
    ⟨(hk 107 rfl).trans hsp, (hk 108 rfl).trans hcnt', rfl⟩
    (fun st' h' ↦ .inr h') (fun h0 ↦ hgot.elim (·.2.2) fun h ↦ absurd h0 h.1)
    (fun h0 ↦ ⟨hI.pos, ⟨hs.cap.toNat, hle, List.mem_append_left _ hsb⟩, hcu, by
      rw [hnb h0]
      exact List.mem_singleton_self _⟩) h2'.re fun h0 g3 st3 h3 ↦ .done _ (.inl ?_)
  have hk3 : ∀ j, j < 109 → g3 j = g j := fun j hj ↦
    (h3.p.1 j (decide_eq_true (Nat.lt_succ_of_lt hj))).trans (hk j (decide_eq_true hj))
  have e109 : g3 109 = g2 109 := h3.p.1 109 rfl
  obtain ⟨σ3, hH3⟩ := h3.held hC G hX (i' := 549) (ret' := 0) rfl
  obtain ⟨σ4, hS4⟩ := h3.p.2.2.1
  refine ⟨y0, t, u, mk, e, sm, g3, nb, tb', σ3, fb, hT.congr fun j hj ↦ hk3 j ?_, hF.congr (fun j hj ↦ hk3 j ?_)
    fun q ⟨r, hr, hq⟩ ↦ hS4.eq (hC.sofar.live_safe (hC.sofar.live_of_lv (List.mem_append_right _ hr)) hq), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  · rw [e109]
    exact h3.p.2.2.2.1
  · rw [hnb h0] at hH3
    rw [e109, hk3 65 (by decide)]
    exact hH3

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
