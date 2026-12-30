module

public import ProverX64V3Clmul.Execute.WalkMem.WalkIn
public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Exits
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Last

/-!
# `segments::run`'s part a2 (x86-64): the checked iterations, `reserve`, `grow_to`

**`checks_any`**: from the check of iteration 3 (1123) to the dispatch (1873, `Ready`, with the pool's state), or, in a pass without a
dispatch, to the epilogue or the loop's head (`Leaves`), or the run stops.

- `PassRows.passE`: the rows of the pass, for the dispatch;
- `ready_of`: the facts at 1873 give the cut's;
- `iter_cut`, `mid_cut`: one checked iteration, with the call of its walk; `LaterWalks`: the calls after iteration `k`'s; **`checks_cut`**: the part with its three calls;
- `iter_cut_back`, `mid_cut_back`, `LaterBack`, **`checks_cut_back`**: the same with the return of each walk (`WalkBack`); the forms without it follow from them;
- `one_iter`: one checked iteration before `FIRST`; `end_iter`: iteration `FIRST` and the dispatch's preparation.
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
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.WalkMem (LanesPin)

public section

section
variable [Kraken.Labels] {c : Ctx} {s t w : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} {p : Prediction
    Arg} {n : Nat}

/-- **The rows of a pass that dispatches** `p` from `w`. -/
theorem passE_of (h : PassRows c s t w es') (hP : Pass c s t p n w)
    (hgo : GoOk c ((execDriver c.plan).prepare w (reach p n)) (c.es0 ++ es')) :
    PassE c p n ((execDriver c.plan).prepare w (reach p n)) es' := by
  obtain ⟨rs, rs1, rs2, rfl, hE, h1, h2⟩ := h
  refine ⟨hgo, rs ++ rs1 ++ rs2, rfl, fun w' y s' gs rows rs'' hD hR hS hL ↦ ?_⟩
  have := hE y _ (.dispatch hP.walk h1 hP.prep h2 hD hR hS hL)
  simpa only [List.append_assoc] using this

/-- A walk that stopped at the stream's count has streams. -/
theorem streams_pos {k : Nat} (h : ((execInterp (T := GPow) c.plan).cursors w)[p.stream]? = some k) : 0 <
    w.2.1.streams.size := by
  have h1 := (List.getElem?_eq_some_iff.mp h).1
  have h2 : ((execInterp (T := GPow) c.plan).cursors w).length = w.2.1.streams.size := by
    show ((w.2.1.streams.map (·.next)).toList).length = _
    simp
  omega

omit [Kraken.Labels] in
/-- The dispatch's bounds. -/
theorem bs_getD {q j : Nat} (hj : j < q + 1) : (bounds n q).getD j 0 = bd n q j := by
  unfold bounds
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

end

variable [Host] {c : Ctx} {X : Px a2Fx} {p : Prediction Arg} {n q k : Nat} {hc hd ha : VecHdr} {fb : List Region}
  {s t u w : WalkState GPow} {es es' : List ProverAsm.Model.Trace.Emit} {g g0 gS : Nat → BitVec 64} {dS : DataMem}
  {st st0 : MachineState} {R : MachineState → Prop} {b : BitVec 64}

/-- **The dispatch's cut** (1873), with the pool's state. -/
theorem ready_of (G : Lib X.c) (H : AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es') g0 st0) (hq : q = segmentCount n
    X.c.threads)
    (hP : Pass X.c s t p n w) (hrows : PassRows X.c s t w es') (hR : RdyI X p n q hc hd ha b w (X.c.es0 ++ es') gS dS g st) :
    ∃ yp bl own σ tb, Ready X.c s t yp p n es' bl own σ tb st ∧ PoolAt X.c σ tb (bl ++ own) st.data.dmem := by
  have hA := hR.atR
  have hG := H.gs
  obtain ⟨hgs, h280, hdf, σ, bl, tb, ML⟩ := hA.p
  have hg : ∀ j, a2Fx j = true → g j = X.g0 j := fun j hj ↦ (hgs j hj).trans (hR.gs j hj)
  have hgb : BaseG X.c X.it g := Merge.baseG_of_low H.ok.g fun j hj ↦ hg j (decide_eq_true (.inl (by omega)))
  have hRg : (ready.regions g)[0]? = some (X.c.R - 8#64, 2456) := by
    rw [show ready.regions g = baseRegions X.c from
      (hgb.regions 1873 _ _ [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)]
    rfl
  -- the frame's words
  have hw : ∀ {o j : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ ready.words →
      WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 o) 8 (g j).toNat := fun h ↦ by
    have h' := word_at hA h hRg
    rwa [Merge.frame_add] at h'
  have hfr : ∀ {o k v : Nat}, o + k ≤ 2448 → WordAt dS (X.c.R + BitVec.ofNat 64 o) k v →
      WordAt st.data.dmem (X.c.R + BitVec.ofNat 64 o) k v := fun ho h ↦
    h.of_agree fun i hi ↦ ML.frame _ (inRange_off (by omega))
  have h280' : g 280 = b := h280.trans hR.g280
  obtain ⟨p1, p2⟩ := pred_move (fb := fb) hR.pred hR.args (d' := st.data.dmem)
    (fun i hi ↦ ML.frame _ (inRange_off (o := 328) (by omega)))
    fun r ⟨y, hy, hin⟩ ↦ ML.own_same r ⟨y, List.mem_append_right _ (H.own.symm ▸ hy), hin⟩
  have hlt : q + 1 < 2 ^ 64 := by
    have := hR.len.2
    rw [← this]
    exact wordOf_lt_pow _ _ 8
  have h72 : WordAt st.data.dmem (X.c.R + 72#64) 8 (segmentCount n X.c.threads) := by
    have h := hw (o := 72) (j := 201) (by decide)
    rwa [hg 201 rfl, hG.g201, ← hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hq] at h
  have h256 : WordAt st.data.dmem (X.c.R + 256#64) 8 (reach p n) := by
    have h := hw (o := 256) (j := 204) (by decide)
    have hr : reach p n < 2 ^ 64 := Nat.lt_trans (fits_of_ready hP.prep).reach (by decide)
    rwa [hg 204 rfl, hG.g204, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr] at h
  have h112 : WordAt st.data.dmem (X.c.R + 112#64) 8 b.toNat := by
    have h := hw (o := 112) (j := 280) (by decide)
    rwa [h280'] at h
  have env := ML.pre.env G.kit G.align ML.sofar
  have hdis : Disjoint (bl ++ ([(b, 8 * (q + 1))] ++ X.own)) := by
    refine LoopEntry.disjoint_append_iff.mpr ⟨(LoopEntry.disjoint_append_iff.mp ML.pre.disj).2.1, hR.own, fun x hx y hy ↦ ?_⟩
    exact ProverX64V3Clmul.KeccakGkr.apart_of_pairwise ML.sofar.apart.2.1 (ML.sofar.live_of_lv (List.mem_append_left _ hx))
      (ML.sofar.live_of_lv (List.mem_append_right _ hy)) fun e ↦ ML.own_off y hy (e ▸ hx)
  have hsub : ∀ {r : Region}, r ∈ chkOwn hc hd ha fb → r ∈ [(b, 8 * (q + 1))] ++ X.own := fun hr ↦
    List.mem_append_right _ (H.own.symm ▸ hr)
  refine ⟨(execDriver X.c.plan).prepare w (reach p n), bl, [(b, 8 * (q + 1))] ++ X.own, σ, tb, ?_, ML.pool⟩
  exact {
    base := base_of_at2 hA (C := ready) rfl G.layout hdf ML.sofar
    pass := ⟨w, hP, rfl⟩
    passE := passE_of hrows hP ML.pre.goOk
    env := env
    pre := ML.pre
    slots := ⟨X.it, sc_headSlots hA (C := ready) rfl hgb⟩
    pred := ⟨hc, hd, ha, p1, p2, fun _ h ↦ hsub (chkOwn_sub.1 h),
      fun _ h ↦ hsub (chkOwn_sub.2.1 h), fun _ h ↦ hsub (chkOwn_sub.2.2 h)⟩
    bounds := ⟨b, h112, hq ▸ hfr (o := 80) (by decide) hR.len, fun j hj ↦ by
        rw [← hq] at hj
        rw [show Pass.bs n X.c.threads = bounds n q by rw [hq]; rfl, bs_getD hj]
        refine (hR.fill j hj).of_agree fun i hi ↦ ML.own_same _ ⟨_, List.mem_cons_self, inRange_off (by omega)⟩,
      hq ▸ List.mem_cons_self, (hA.m.regs .rbx (.var 280) rfl).trans h280'⟩
    segs := h72
    reach := h256
    ownLive := fun y hy ↦ have hl := ML.sofar.live_of_lv (List.mem_append_right bl hy); ⟨hl, (ML.sofar.apart.2.2 y
        hl).2.2.2.2.1⟩
    ownApart := hdis
    blocks := ⟨hc, hd, ha, b, fb, p1, p2, h112, by
        rw [H.own, ← hq]
        exact List.perm_append_comm,
      (g 205).toNat % 256, by
        have h := sc_known hA (w := ⟨0, 15, 1, .var 205⟩) (by decide) (j := 0) (by decide)
        rw [show (ready.envAt X.c.k g st.data).base 0 = X.c.R - 8#64 from Env.base_eq (n := 2456) hRg] at h
        refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
        obtain rfl : i = 0 := by omega
        have e : X.c.R + 7#64 + BitVec.ofNat 64 0 = X.c.R - 8#64 + BitVec.ofNat 64 (15 + 0) := by
          rw [Merge.frame_add X.c 7]
          exact BitVec.add_zero _
        rw [e, h, ProverX64V3Clmul.Hints.byteOf_eq']
        congr 1
        rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
        exact UInt8.toNat_inj.mp (by simp [show Sym.eval (ready.envAt X.c.k g st.data) (.var 205) = g 205 from rfl]),
      fun e ↦ by
        rw [hg 205 rfl] at e
        obtain ⟨y, h1, h2⟩ := hG.flag0 e
        refine ⟨y, h1, ?_⟩
        have h := hw (o := 48) (j := 206) (by decide)
        rwa [hg 206 rfl, h2] at h,
      fun e ↦ hG.flag1 (by rwa [hg 205 rfl] at e)⟩ }

/-- **The pass has ended without a dispatch**: at the epilogue, or at the loop's head. -/
@[expose] def Leaves (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := ((AtRet c st ∧ LastPass c s) ∨ AtHead c s st) ∧ NoReady c s

/-- `Leaves` with `AtRetPin`. -/
@[expose] def LeavesPin [LanesPin] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := ((AtRetPin c st ∧ LastPass c s) ∨ AtHead c s st) ∧ NoReady c s

/-- The pass from `s`, its first walk stopped at `t`: what the exits take. -/
structure FromHead (c : Ctx) (s t : WalkState GPow) : Prop where
  walk : Walk (execInterp c.plan) .first s (.ok (true, t))
  cont : Cont c s

/-- **What stays the same in the checked iterations.** -/
structure ItK [Host] (c : Ctx) (t : WalkState GPow) (p : Prediction Arg) (n q : Nat) : Prop where
  fits : Fits p n q
  segs : q = segmentCount n c.threads
  stride : 0 < p.stride
  curs : min p.at2.cursors.length p.dcur.length < 2 ^ 60
  args : ArgsFit p (Pass.bs n c.threads)
  /-- The checks' walks start where `walk::<Mem>` permits (`WalkIn`): the stream is one of the run's, the lists are within the steps. -/
  stream : p.stream < t.2.1.streams.size
  sizes : SizesBy t

/-- What the walk to iteration `k` needs of its start. -/
theorem ItK.walkIn (I : ItK c t p n q) (h : Reaches (execInterp c.plan) t u) (k : Nat) : WalkMem.WalkIn (toExecStop (p.stop k)) u where
  stopIn _ _ _ e := by
    cases e
    exact I.stream.trans_eq (WalkMem.streams_reaches h).symm
  sizes := I.sizes.reaches h

/-- **`iter_cut` with the return** of the walk: from the call the return, or a stop in the walk; and what comes after it from the return on. -/
theorem iter_cut_back [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp)
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kF : ∀ (X : Px a2Fx) w es2 g1 st1 g' st', X.c = c → AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es2) g1 st1 → Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) →
      Rest c t p n (k + 1) w → (3 < k → 0 < w.1.used) → PassRows c s t w es2 → X.At fe [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) (fun r ↦ Stp r ∨ WalkBack c u (toExecStop (p.stop k)) w r ∧ Eventually (step1 Host.exe) R r) w) st := by
  have h22 : 22 ≤ n := by have := I.fits.two; have := I.fits.le; omega
  have hcl : u.1.Clean := by
    obtain ⟨-, -, -, bl, σ, tb, hC, -⟩ := hA.p
    exact hC.going.go.counts.2
  have hwk := walk_walk c.plan (p.stop k) _ u.2.2 u.1 u.2.1 le_rfl
  refine (check_cut_back G hwalk hA (by omega)).mono fun _ ⟨a, h0⟩ ↦ ⟨a, h0.mono fun st1 h1 ↦ ?_⟩
  rcases h1 with ⟨hb, g1, h1⟩ | h1
  swap
  · exact .inl h1
  refine .inr ⟨hb, ?_⟩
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

/-- **An iteration's walk and tests** (1123 to 1451), with the call of the walk; the steps `es'` pushed since the entry; or the pass ends. -/
theorem iter_cut [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kF : ∀ (X : Px a2Fx) w es2 g1 st1 g' st', X.c = c → AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es2) g1 st1 → Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) →
      Rest c t p n (k + 1) w → (3 < k → 0 < w.1.used) → PassRows c s t w es2 → X.At fe [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) R w) st :=
  (iter_cut_back G L I h3 h5 hr hF hwalk hstop hX hA hrows kF).mono fun _ ⟨a, h⟩ ↦ ⟨a, h.bind fun _ h ↦ h.elim (fun h ↦ .done _ (hstp _ h)) And.right⟩

/-- **An iteration's walk and tests** (1123 to 1451), the steps `es'` pushed since the entry; or the pass ends. -/
theorem one_iter [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kF : ∀ (X : Px a2Fx) w es2 g1 st1 g' st', X.c = c → AwI X X.c p n hc hd ha fb k w (X.c.es0 ++ es2) g1 st1 →
      Rest c t p n (k + 1) w → (3 < k → 0 < w.1.used) → PassRows c s t w es2 → X.At fe [] (fun _ _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  (iter_cut G L I h3 h5 hr hF hwalk hstp hstop hX hA hrows fun X w es2 g1 st1 g' st' e H _ ↦ kF X w es2 g1 st1 g' st' e H).bind fun _ h ↦ h.2

/-- **`mid_cut` with the return** of the walk. -/
theorem mid_cut_back [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k < 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp)
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kN : ∀ w es2 g' st', Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) → Rest c t p n (k + 1) w → PassRows c s t w es2 →
      At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb (k + 1) w (c.es0 ++ es2)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) (fun r ↦ Stp r ∨ WalkBack c u (toExecStop (p.stop k)) w r ∧ Eventually (step1 Host.exe) R r) w) st :=
  iter_cut_back G L I h3 (Nat.le_of_lt h5) hr hF hwalk hstop hX hA hrows fun X w es2 g1 st1 g' st' e H hw hr' _ hrows' h ↦ by
    subst e
    exact next_check G H h5 h fun g2 st2 h2 ↦ kN w es2 g2 st2 hw hr' hrows' h2

/-- **An iteration before `FIRST`** (1123 to 1123), with the call of its walk, or the pass ends. -/
theorem mid_cut [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k < 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kN : ∀ w es2 g' st', Walk (execInterp c.plan) (p.stop k) u (.ok (true, w)) → Rest c t p n (k + 1) w → PassRows c s t w es2 →
      At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb (k + 1) w (c.es0 ++ es2)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (toExecStop (p.stop k)) w ∧ Eventually (step1 Host.exe) R w) st :=
  (mid_cut_back G L I h3 h5 hr hF hwalk hstop hX hA hrows kN).mono fun _ ⟨a, h⟩ ↦ ⟨a, h.bind fun _ h ↦ h.elim (fun h ↦ .done _ (hstp _ h)) And.right⟩

/-- **An iteration before `FIRST`** (1123 to 1123), or the pass ends. -/
theorem mid_iter [LanesPin] (G : Lib c) (L : A2Lib c) (I : ItK c t p n q) (h3 : 3 ≤ k) (h5 : k < 5) (hr : Rest c t p n k u) (hF : FromHead c s t)
    {Stp : MachineState → Prop} (hwalk : WalkFromPin c u (toExecStop (p.stop k)) Stp) (hstp : ∀ st', Stp st' → R st')
    (hstop : ∀ st', AllocAbort st' → R st') (hX : ∀ st', LeavesPin c s st' → R st')
    (hA : At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb k u (c.es0 ++ es')) g st c.rel)
    (hrows : PassRows c s t u es')
    (kN : ∀ w es2 g' st', Rest c t p n (k + 1) w → PassRows c s t w es2 →
      At2 c.k c.m0 frameSize (Out c) NoH chk (ChkI c p n hc hd ha fb (k + 1) w (c.es0 ++ es2)) g' st' c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  (mid_cut G L I h3 h5 hr hF hwalk hstp hstop hX hA hrows fun w es2 g' st' _ ↦ kN w es2 g' st').bind fun _ h ↦ h.2

/-- **`LOW` in the program's data**, from the entry's precondition. -/
theorem lowOk_of (h : Leave.EntryPre c) : LowOk c where
  bytes := h.segRo.1.2.2.2.1
  noWrap := (h.segRo.2 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2.1

/-- The directive after the call for the walk to iteration `k`. -/
@[expose] def walkRet (k : Nat) : Nat := if k = 1 then 98 else if k = 2 then 373 else 1134

/-- **From the call `w` of the walk to iteration `k`, from the model's state `x`, `r` more walks**, to the mark `mk` at `pc`: each is called from the state `x'` where the model's walk before it
stops. After the last of them `Fin`. In the place of each call and of `Fin` the pass may be over (`Out`). -/
@[expose] def LaterWalks (c : Ctx) (pc mk : Nat) (Out Fin : MachineState → Prop) : Nat → Nat → WalkState GPow → MachineState → Prop
  | 0 => fun _ _ w ↦ Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin q) w
  | r + 1 => fun k x w ↦ Eventually (step1 Host.exe) (fun q ↦ Out q ∨ ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧
      AtWalk c (walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧ LaterWalks c pc mk Out Fin r (k + 1) x' q) w

/-- The calls passed over. -/
theorem LaterWalks.all {pc mk r : Nat} {x : WalkState GPow} {Out Fin : MachineState → Prop} (h : LaterWalks c pc mk Out Fin r k x st) : Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin q) st := by
  induction r generalizing k x st with
  | zero => exact h
  | succ r ih => exact Eventually.bind h fun q hq ↦ hq.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, _, _, h⟩ ↦ ih h

/-- **From the call `w` of the walk to iteration `k`, from the model's state `x`, `r` more walks**, to the mark `mk` at `pc`: the return of the call at `w` (`WalkBack`), or a stop in the walk (`St`); from the
return the next call, from the state where the model's walk before it stops. After the last return `Fin`. In the place of each next call and of `Fin` the pass may be over (`Out`). -/
@[expose] def LaterBack (c : Ctx) (pc mk : Nat) (St Out Fin : MachineState → Prop) : Nat → Nat → WalkState GPow → MachineState → Prop
  | 0 => fun k x w ↦ Eventually (step1 Host.exe) (fun v ↦ St v ∨ WalkBack c x (.at pc mk k) w v ∧ Eventually (step1 Host.exe) (fun q ↦ Out q ∨ Fin q) v) w
  | r + 1 => fun k x w ↦ Eventually (step1 Host.exe) (fun v ↦ St v ∨ WalkBack c x (.at pc mk k) w v ∧ Eventually (step1 Host.exe) (fun q ↦ Out q ∨
      ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧ AtWalk c (walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧ LaterBack c pc mk St Out Fin r (k + 1) x' q) v) w

/-- The walks up to a later state in the place of `Fin`, with more ends `Out'`. -/
theorem LaterBack.fin {c : Ctx} {w : MachineState} {St Out Out' Fin Fin' : MachineState → Prop} {pc mk r k : Nat} {x : WalkState GPow} (h : LaterBack c pc mk St Out Fin r k x w)
    (hO : ∀ q, Out q → Out' q) (hf : ∀ q, Fin q → Eventually (step1 Host.exe) (fun q ↦ Out' q ∨ Fin' q) q) : LaterBack c pc mk St Out' Fin' r k x w := by
  induction r generalizing k x w with
  | zero => exact Eventually.mono h fun _ hq ↦ hq.imp_right fun ⟨a, h⟩ ↦ ⟨a, h.bind fun q hq ↦ hq.elim (fun h ↦ .done _ (.inl (hO _ h))) (hf q)⟩
  | succ r ih => exact Eventually.mono h fun _ hq ↦ hq.imp_right fun ⟨a, h⟩ ↦ ⟨a, h.mono fun _ hq ↦ hq.imp (hO _) fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', h1, h2, ih h3⟩⟩

/-- The calls without their returns: a stop in a walk and an end after a return are both one of the ends `Out'`. -/
theorem LaterBack.walks {c : Ctx} {w : MachineState} {St Out Out' Fin : MachineState → Prop} {pc mk r k : Nat} {x : WalkState GPow} (h : LaterBack c pc mk St Out Fin r k x w) (hS : ∀ q, St q → Out' q)
    (hO : ∀ q, Out q → Out' q) : LaterWalks c pc mk Out' Fin r k x w := by
  induction r generalizing k x w with
  | zero => exact Eventually.bind h fun _ hv ↦ hv.elim (fun h ↦ .done _ (.inl (hS _ h))) fun ⟨_, h⟩ ↦ h.mono fun _ hq ↦ hq.imp_left (hO _)
  | succ r ih => exact Eventually.bind h fun _ hv ↦ hv.elim (fun h ↦ .done _ (.inl (hS _ h))) fun ⟨_, h⟩ ↦ h.mono fun _ hq ↦ hq.imp (hO _) fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', h1, h2, ih h3⟩

/-- **`checks_cut` with the returns**: the call of the walk to iteration 3 and its return, the calls for iterations 4 and 5 with their returns, then the dispatch (1873).
A stop in a walk (`Stp`) is only between a call and its return; after a return the pass may be over with no dispatch, or at a failed allocation. -/
theorem checks_cut_back [LanesPin] (G : Lib c) (L : A2Lib c) (hz : SizesBy s) {Stp : MachineState → Prop}
    (hwalk : ∀ k w, 3 ≤ k → k ≤ 5 → Rest c t p n k w → WalkMem.WalkIn (toExecStop (p.stop k)) w → WalkFromPin c w (toExecStop (p.stop k)) Stp)
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} (h : Checks c 3 s t u p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (.at p.pc p.stream 3) w ∧
      LaterBack c p.pc p.stream Stp (fun q ↦ LeavesPin c s q ∨ AllocAbort q) (fun st' ↦ ∃ t yp p n es' bl own σ tb, Ready c s t yp p n es' bl own σ tb st' ∧ PoolAt c σ tb (bl ++ own) st'.data.dmem) 2 3 u w) st := by
  have hr : Rest c t p n 3 u := ⟨h.rest, fun h ↦ absurd h (by decide)⟩
  have hH : FromHead c s t := ⟨h.walk, h.cont⟩
  obtain ⟨nf0, heap0, hnf, hql⟩ := h.qual
  have hF : Fits p n (segmentCount n c.threads) := fits_of_qual hnf hql
  have I : ItK c t p n (segmentCount n c.threads) := ⟨hF, rfl, h.stride, h.curs, h.argsFit,
    (WalkMem.WalkIn.at_mark (pc' := p.pc) (n := 3) h.pre.planWF ((going_of_pre h.pre).go.streams.trans_eq (WalkMem.streams_reaches h.rows.reaches))
      h.mark (hz.reaches h.walk.reaches)).stopIn _ _ _ rfl, hz.reaches h.walk.reaches⟩
  obtain ⟨hc, hd, ha, fb, g, hA⟩ := chk_of_checks G.layout h
  refine mid_cut_back G L I (by decide) (by decide) hr hH (hwalk 3 _ (by decide) (by decide) hr (I.walkIn h.rows.reaches 3))
    (fun _ h ↦ .inl (.inr h)) (fun _ h ↦ .inl (.inl h)) hA h.rows fun w3 es3 g3 st3 x3 r4 rows3 h3 ↦ ?_
  refine (mid_cut_back G L I (by decide) (by decide) r4 hH (hwalk 4 _ (by decide) (by decide) r4 (I.walkIn rows3.reaches 4))
    (fun _ h ↦ .inl (.inr h)) (fun _ h ↦ .inl (.inl h)) h3 rows3 fun w4 es4 g4 st4 x4 r5 rows4 h4 ↦ ?_).mono fun _ h ↦ .inr ⟨w3, x3, h⟩
  refine (iter_cut_back G L I (by decide) (by decide) r5 hH (hwalk 5 _ (by decide) (by decide) r5 (I.walkIn rows4.reaches 5))
    (fun _ h ↦ .inl (.inr h)) (fun _ h ↦ .inl (.inl h)) h4 rows4 fun X w5 es5 g5 st5 g6 st6 e H _ r6 hpos rows5 h6 ↦ ?_).mono fun _ h ↦ .inr ⟨w4, x4, h⟩
  subst e
  refine last_walk G L (lowOk_of G.pre) H hF rfl h.stride h.curs (hpos (by decide)) (fun _ h ↦ .inl (.inr h)) h6 (fun hun g7 st7 h7 ↦ ?_) fun hun b gS dS g7 st7 hR ↦
    .done _ (.inr (by
      obtain ⟨yp, bl, own, σ, tb, h1, h2⟩ := ready_of G H rfl ⟨h.walk, r6.ready hun, h.cont⟩ rows5 hR
      exact ⟨t, yp, p, n, es5, bl, own, σ, tb, h1, h2⟩))
  -- an access that a segment would not see
  have hq := r6.seen hun
  exact (H.dropped G (cont_of_prep X.c h.cont h.walk hq) (rows5.contE h.walk hq) h7).mono fun _ ⟨bl, σ, tb, h8⟩ ↦
    .inl (.inl ⟨.inr ⟨t, w5, es5, bl, σ, tb, h.walk, hq, h8⟩, .of_exit h.walk hq⟩)

/-- **The part a2 in any pass, with its calls of `walk::<Mem>`**: from the check of iteration 3 (1123) to the call of the walk to iteration 3 from `u`, then the calls for iterations 4 and 5, then the dispatch
(1873). In the place of each later state the pass may be over: with no dispatch (`LeavesPin`), or in a stop. -/
theorem checks_cut [LanesPin] (G : Lib c) (L : A2Lib c) (hz : SizesBy s) {Stp : MachineState → Prop}
    (hwalk : ∀ k w, 3 ≤ k → k ≤ 5 → Rest c t p n k w → WalkMem.WalkIn (toExecStop (p.stop k)) w → WalkFromPin c w (toExecStop (p.stop k)) Stp)
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} (h : Checks c 3 s t u p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun w ↦ AtWalk c 1134 u (.at p.pc p.stream 3) w ∧
      LaterWalks c p.pc p.stream (fun q ↦ LeavesPin c s q ∨ Stp q ∨ AllocAbort q) (fun st' ↦ ∃ t yp p n es' bl own σ tb, Ready c s t yp p n es' bl own σ tb st' ∧ PoolAt c σ tb (bl ++ own) st'.data.dmem) 2 3 u w) st :=
  (checks_cut_back G L hz hwalk h).mono fun _ ⟨a, h⟩ ↦ ⟨a, h.walks (fun _ h ↦ .inr (.inl h)) fun _ h ↦ h.imp_right .inr⟩

/-- **The part a2 in any pass**: from the check of iteration 3 (1123) to the dispatch (1873) with the pool's state, or the pass ends without a
dispatch, or the run stops: in a walk (`Stp`), or at a failed allocation. -/
theorem checks_any [LanesPin] (G : Lib c) (L : A2Lib c) (hz : SizesBy s) {Stp : MachineState → Prop}
    (hwalk : ∀ k w, 3 ≤ k → k ≤ 5 → Rest c t p n k w → WalkMem.WalkIn (toExecStop (p.stop k)) w → WalkFromPin c w (toExecStop (p.stop k)) Stp)
    {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} (h : Checks c 3 s t u p n es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ t yp p n es' bl own σ tb, Ready c s t yp p n es' bl own σ tb st' ∧
      PoolAt c σ tb (bl ++ own) st'.data.dmem) ∨ LeavesPin c s st' ∨ Stp st' ∨ AllocAbort st') st :=
  (checks_cut G L hz hwalk h).bind fun _ h ↦ h.2.all.mono fun _ h ↦ h.symm.imp_right fun h ↦ h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
