module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.End
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCut
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import ProverAsm.Heavy

/-!
# The calls of `walk::<Mem>` in a pass of `segments::run` as cuts (x86-64): the checked iterations

`checks_any` goes over the walks to iterations 3, 4 and 5. Here the states at these calls are named, in their order, before the dispatch. The proofs up to a call and after its return are main's.

- `LaterWalks`: the calls after iteration `k`'s, each from the state where the walk before it stopped;
- `check_cut`, `iter_cut`, `mid_cut`: `check_call`, `one_iter` and `mid_iter`, cut at the call; **`checks_cut`**: `checks_any` with its three calls.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0 inRange_off)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Own (wordOf_8)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.WalkMem (StopAtE)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)

@[expose] public section

/-- The directive after the call for the walk to iteration `k`. -/
def walkRet (k : Nat) : Nat := if k = 1 then 98 else if k = 2 then 373 else 1134

/-- **From the call `w` of the walk to iteration `k`, from the model's state `x`, `r` more walks**, to the mark `mk` at `pc`: each is called from the state `x'` where the model's walk before it
stops. After the last of them `Fin`. In the place of each call and of `Fin` the pass may be over (`Out`). -/
def LaterWalks [Host] (c : Ctx) (pc mk : Nat) (Out Fin : MachineState → Prop) : Nat → Nat → WalkState GPow → MachineState → Prop
  | 0 => fun _ _ w ↦ Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin q) w
  | r + 1 => fun k x w ↦ Eventually (step1 Host.exe) (fun q ↦ Out q ∨ ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧
      AtWalk c (walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧ LaterWalks c pc mk Out Fin r (k + 1) x' q) w

end

public section

section
variable [Host] {c : Ctx} {p : Prediction Arg} {n k : Nat} {hc hd ha : VecHdr} {fb : List Region} {u : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **`check_call`, cut at its call**: from 1123 to the call of the walk to iteration `k`, and from there to its return (1134), or to a stop. -/
theorem check_cut (G : Lib c) {Stp : MachineState → Prop} (hwalk : WalkFrom c u (toExecStop (p.stop k)) Stp)
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u es) g st c.rel) (hk : k < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AwR c p n hc hd ha fb k u es g' st') ∨ Stp st') w) st := by
  obtain ⟨hG, h220, hdf, bl, σ, tb, hC, hP, hAr⟩ := hA.p
  obtain ⟨hregs, hwr, hlim, hS, hww, hok, hcv⟩ := chk_leaf
  have hg := hG.base
  have hso := hC.sofar
  have hL := G.layout
  have hpre := hC.pre G.pre hL
  have hAr' : (chk.withRet 1134).regions g = baseRegions c :=
    (hg.regions 1123 _ _ [] [] [] [] _ 1134 [] [] []).trans (List.append_nil _)
  have hA' := At2.withRet hA hS 1134
  refine At2.walkRet G.placed hA hS wChk 1134 ⟨fun _ ↦ rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have h0 : ((chk.withRet 1134).envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    show ((chk.withRet 1134).regions g)[0]? = _
    rw [hAr']; rfl
  -- the stop's words
  have hpc32 : p.pc < 2 ^ 32 := by rw [← hP.pc.2]; exact wordOf_lt_pow _ _ 4
  have hst32 : p.stream < 2 ^ 32 := by rw [← hP.stream.2]; exact wordOf_lt_pow _ _ 4
  have hstp : StopAtE st1.data.dmem (Ctx.R c + 1744#64) (toExecStop (p.stop k)) := by
    have w0 := Ends.Match.word_written hm1 hww (r := 0) (o := 1752) (n := 8) (v := .var 200) (by simp) h0 (by decide)
    have w1 := Ends.Match.word_written hm1 hww (r := 0) (o := 1760) (n := 4) (v := .un .trunc .W32 (.var 219)) (by simp) h0
      (by decide)
    have w2 := Ends.Match.word_written hm1 hww (r := 0) (o := 1768) (n := 8) (v := .var 220) (by simp) h0 (by decide)
    have e200 : (g 200).toNat % 256 ^ 8 = 2 + 2 ^ 32 * p.pc := by
      rw [hG.g200, BitVec.toNat_ofNat]
      omega
    have e219 : (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.un .trunc .W32 (.var 219))).toNat % 256 ^ 4 =
        p.stream := by
      show (UnOp.apply .trunc .W32 (g 219)).toNat % 256 ^ 4 = _
      rw [hG.g219]
      simp only [UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
      omega
    have e220 : (g 220).toNat % 256 ^ 8 = k := by
      rw [h220, BitVec.toNat_ofNat]
      omega
    have add : ∀ a b : Nat, c.R + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.R + BitVec.ofNat 64 (a + b) := fun a b ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [Merge.frame_add c 1744, show (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.var 200)).toNat % 256 ^ 8 =
      2 + 2 ^ 32 * p.pc from e200] at w0
    rw [Merge.frame_add c 1752, e219] at w1
    rw [Merge.frame_add c 1760, show (Sym.eval ((chk.withRet 1134).envAt c.k g st.data) (.var 220)).toNat % 256 ^ 8 =
      k from e220] at w2
    obtain ⟨a1, a2⟩ := word_halves w0 (by decide)
    exact ⟨a1, a2, (add 1744 8).symm ▸ w1, (add 1744 16).symm ▸ w2⟩
  refine .done _ ⟨at_walk G.pre hL hA' (fun _ _ ↦ by rw [hAr']) hpre hso hdf hm1 hregs hwr hlim hpc1 hstp, (walk_call G.pre hL hwalk G.pre.table.1 (i' := 1134) (ret' := 0) (B := aw) rfl hg hA'
    (fun _ _ ↦ by rw [hAr']) hpre hso (fun b hb hm ↦ not_apart_self (hC.pos (List.mem_append_right _ hb))
      ((List.pairwise_append.mp hC.apart.2).2.2 b hm b hb)) hdf hm1 hregs hwr hlim (by decide) hC.site hpc1 hstp
    (fun r b n hr h ↦ by
      rw [hAr', List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
      cases h)
    (σs := []) (res := []) (resM := resAw) (by decide) (by decide) hok hcv).bind fun st2 h2 ↦ h2.elim (fun h2 ↦ ?_)
      fun h2 ↦ .done _ (.inr h2)⟩
  -- the walk's return
  obtain ⟨g', hg'⟩ : ∃ g', g' = gC [] [] resAw ((chk.withRet 1134).envAt c.k g st.data) st2.data := ⟨_, rfl⟩
  rw [← hg'] at h2
  have gk : ∀ j, (exOf [] resAw).contains j = false → g' j = g j := fun j hj ↦ by
    rw [hg']
    exact gC_gok [] [] resAw ((chk.withRet 1134).envAt c.k g st.data) st2.data j hj
  have g220 : g' 220 = BitVec.ofNat 64 k := (gk 220 (by decide)).trans h220
  have gkp : ∀ i < 12, g' (207 + i) = g (207 + i) := fun i hi ↦ gk _ (by
    have : ∀ i < 12, (exOf [] resAw).contains (207 + i) = false := by decide
    exact this i hi)
  obtain ⟨hB2, m1, σ', nb, tb', hl, hW, hP1⟩ := h2.p
  have hG' : ChkG c p n fb g' := by
    have k1 : ∀ j ∈ [200, 201, 202, 203, 204, 205, 206, 219], g' j = g j := fun j hj ↦ gk j (by revert j; decide)
    exact ⟨hB2, (k1 200 (by decide)).trans hG.g200, (k1 201 (by decide)).trans hG.g201, (k1 202 (by decide)).trans hG.g202,
      (k1 203 (by decide)).trans hG.g203, (k1 204 (by decide)).trans hG.g204, (k1 219 (by decide)).trans hG.g219,
      by rw [k1 205 (by decide), k1 206 (by decide)]; exact hG.flag0, by rw [k1 205 (by decide)]; exact hG.flag1⟩
  -- the prediction, in the call's memory
  have b1 := predW_bytes hA (i' := 1123) (ret' := 0) rfl (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ h)))
  have b2 := predW_bytes h2 (i' := 1134) (ret' := 0) (vregs' := []) rfl (fun _ h ↦ List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ h)))
  have hf : AgreeAt st.data.dmem st2.data.dmem (c.R + 328#64) 96 := predW_agree b1 b2 gkp
  have ho : ∀ q, InRegions (chkOwn hc hd ha fb) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨b, hb, hin⟩ ↦
    (hW.back.own_same hL hC.apart q ⟨b, hb, hin⟩).trans
      (hl.out q (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) hin).2)
  obtain ⟨p1, p2⟩ := pred_move hP hAr hf ho
  exact .done _ (.inl ⟨g', hG', g220, ⟨bl, σ, tb, _, hC.apart, h2⟩, p1, p2⟩)

end

section
variable [Host] {c : Ctx} {p : Prediction Arg} {n q k : Nat} {hc hd ha : VecHdr} {fb : List Region} {s t u : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
  {g : Nat → BitVec 64} {st : MachineState} {R : MachineState → Prop}

/-- **`one_iter`, cut at its call.** -/
theorem iter_cut (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFrom c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', Leaves c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kF : ∀ (X : Px a2Fx) w es2 g1 st1 g' st', X.c = c → AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es2) g1 st1 → Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) →
      Rest c t p n (k + 1) w → (3 < k → 0 < w.1.used) → PassRows c s t w es2 → X.At fe [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) R w) st := by
  have h22 : 22 ≤ n := by have := I.fits.two; have := I.fits.le; omega
  have hcl : u.1.Clean := by
    obtain ⟨-, -, -, bl, σ, tb, hC, -⟩ := hA.p
    exact hC.going.go.counts.2
  have hwk := walk_walk c.plan (p.stop k) _ u.2.2 u.1 u.2.1 le_rfl
  refine (check_cut G hwalk hA (by omega)).mono fun _ ⟨a, h0⟩ ↦ ⟨a, h0.bind fun st1 h1 ↦ ?_⟩
  rcases h1 with ⟨g1, h1⟩ | h1
  swap
  · exact .done _ (hstp _ h1)
  rcases hres : ProverAsm.Model.Execute.walk c.plan (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 with e | ⟨b, w⟩
  · -- the walk's error
    have hq := hr.err h5 (walk_error hres)
    exact (h1.error G hres (hF.cont _ (Loops.err hF.walk (body_of_exit hq)))).mono fun _ h ↦ hX _ ⟨.inl ⟨h, .of_body hF.walk (body_of_exit hq) nofun⟩, .of_exit hF.walk hq⟩
  rw [hres] at hwk
  cases b with
  | false =>
    -- the program's end
    have hq := hr.brk h5 (w := w) hwk
    obtain ⟨rows, e1, e2⟩ := hrows.brk hcl hF.walk hwk hq
    exact (h1.done G hres e1 (hF.cont _ (Loops.brk hF.walk (body_of_exit hq))) e2).mono fun _ h ↦ hX _ ⟨.inl ⟨h, .of_body hF.walk (body_of_exit hq) nofun⟩, .of_exit hF.walk hq⟩
  | true =>
  have hw : Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) := hwk
  obtain ⟨X, H⟩ := h1.stopped G hw
  obtain ⟨es2, he⟩ : ∃ es2, es2 = es' ++ walkEmits c.plan c.prog (toExecStop (p.stop k)) u.2.2 u.1 u.2.1 := ⟨_, rfl⟩
  have hrows' : PassRows c s t w es2 := he ▸ hrows.next hcl hw
  rw [List.append_assoc, ← he] at H
  have hXc := H.ctx
  subst hXc
  refine iter_walk G L H I.fits (I.fits.n32 I.stride) (by omega) (by omega)
    (streams_pos (c := X.c) (p := p) (k := k) (at_reached hw rfl).2.2) I.curs I.args.1 (fun a ha ↦ ?_) hstop
    (fun hn g' st' h ↦ ?_) fun hs har g' st' h ↦ have ⟨hr', htc⟩ := hr.next h5 hw hs har
      kF X w es2 g1 st1 g' st' rfl H hw hr' (fun hk ↦ used_pos H.core.going.go.counts.2 (htc hk)) hrows' h
  swap
  · -- not as predicted
    have hq := hr.cont h5 hw hn
    exact (H.dropped G (cont_of_prep X.c hF.cont hF.walk hq) (hrows'.contE hF.walk hq) h).mono fun _ ⟨bl, σ, tb, h⟩ ↦
      hX _ ⟨.inr ⟨t, w, es2, bl, σ, tb, hF.walk, hq, h⟩, .of_exit hF.walk hq⟩
  have h1 := I.args.2 5 (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), by
    show 5 + 0 * (n - 1 - 5) / _ = 5
    rw [Nat.zero_mul, Nat.zero_div]⟩) a ha
  have h2 := p.start_fp_mono h5
  omega

/-- **`mid_iter`, cut at its call.** -/
theorem mid_cut (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k < 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFrom c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', Leaves c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kN : ∀ w es2 g' st', Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) → Rest c t p n (k + 1) w → PassRows c s t w es2 →
      At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb (k + 1) w (c.es0 ++ es2)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) R w) st :=
  iter_cut G L I h3 (Nat.le_of_lt h5) hr hF hwalk hstp hstop hX hA hrows fun X w es2 g1 st1 g' st' e H hw hr' _ hrows' h ↦ by
    subst e
    exact next_check G H h5 h fun g2 st2 h2 ↦ kN w es2 g2 st2 hw hr' hrows' h2

/-- **`checks_any` with its calls of `walk::<Mem>`**: from the check of iteration 3 (1123) to the call of the walk to iteration 3 from `u`, then the calls for iterations 4 and 5, then the dispatch
(1873). In the place of each later state the pass may be over: with no dispatch (`Leaves`), or in a stop. -/
theorem checks_cut (G : Lib c) (L : A2Lib c) (hz : SizesBy s) {Stp : MachineState → Prop}
    (hwalk : ∀ k w, 3 ≤ k → k ≤ 5 → Rest c t p n k w → WalkMem.WalkIn (toExecStop (p.stop k)) w → WalkFrom c w (toExecStop (p.stop k)) Stp)
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} (h : Checks c 3 s t u p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (.at p.pc p.stream 3) w ∧
      LaterWalks c p.pc p.stream (fun q ↦ Leaves c s q ∨ Stp q ∨ AllocAbort q) (Face1873 c s) 2 3 u w) st := by
  have hr : Rest c t p n 3 u := ⟨h.rest, fun h ↦ absurd h (by decide)⟩
  have hH : FromHead c s t := ⟨h.walk, h.cont⟩
  obtain ⟨nf0, heap0, hnf, hql⟩ := h.qual
  have hF : Fits p n (segmentCount n c.threads) := fits_of_qual hnf hql
  have I : ItK c t p n (segmentCount n c.threads) := ⟨hF, rfl, h.stride, h.curs, h.argsFit,
    (WalkMem.WalkIn.at_mark (pc' := p.pc) (n := 3) h.pre.planWF ((going_of_pre h.pre).go.streams.trans_eq (WalkMem.streams_reaches h.rows.reaches))
      h.mark (hz.reaches h.walk.reaches)).stopIn _ _ _ rfl, hz.reaches h.walk.reaches⟩
  obtain ⟨hc, hd, ha, fb, g, hA⟩ := chk_of_checks G.layout h
  refine mid_cut G L I (by decide) (by decide) hr hH (hwalk 3 _ (by decide) (by decide) hr (I.walkIn h.rows.reaches 3)) (fun _ h ↦ .inl (.inr (.inl h)))
    (fun _ h ↦ .inl (.inr (.inr h))) (fun _ h ↦ .inl (.inl h)) hA h.rows fun w3 es3 g3 st3 x3 r4 rows3 h3 ↦ ?_
  refine (mid_cut G L I (by decide) (by decide) r4 hH (hwalk 4 _ (by decide) (by decide) r4 (I.walkIn rows3.reaches 4)) (fun _ h ↦ .inl (.inr (.inl h)))
    (fun _ h ↦ .inl (.inr (.inr h))) (fun _ h ↦ .inl (.inl h)) h3 rows3 fun w4 es4 g4 st4 x4 r5 rows4 h4 ↦ ?_).mono fun _ h ↦ .inr ⟨w3, x3, h⟩
  refine (iter_cut G L I (by decide) (by decide) r5 hH (hwalk 5 _ (by decide) (by decide) r5 (I.walkIn rows4.reaches 5)) (fun _ h ↦ .inl (.inr (.inl h)))
    (fun _ h ↦ .inl (.inr (.inr h))) (fun _ h ↦ .inl (.inl h)) h4 rows4 fun X w5 es5 g5 st5 g6 st6 e H _ r6 hpos rows5 h6 ↦ ?_).mono fun _ h ↦ .inr ⟨w4, x4, h⟩
  subst e
  refine last_walk G L (lowOk_of G.pre) H hF rfl h.stride h.curs (hpos (by decide)) (fun _ h ↦ .inl (.inr (.inr h))) h6 (fun hun g7 st7 h7 ↦ ?_) fun hun b gS dS g7 st7 hR ↦
    .done _ (.inr (by
      obtain ⟨yp, bl, own, σ, tb, h1, h2⟩ := ready_of G H rfl ⟨h.walk, r6.ready hun, h.cont⟩ rows5 hR
      exact ⟨t, yp, p, n, es5, bl, own, σ, tb, h1, h2⟩))
  -- an access that a segment would not see
  have hq := r6.seen hun
  exact (H.dropped G (cont_of_prep X.c h.cont h.walk hq) (rows5.contE h.walk hq) h7).mono fun _ ⟨bl, σ, tb, h8⟩ ↦
    .inl (.inl ⟨.inr ⟨t, w5, es5, bl, σ, tb, h.walk, hq, h8⟩, .of_exit h.walk hq⟩)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.checks_cut
