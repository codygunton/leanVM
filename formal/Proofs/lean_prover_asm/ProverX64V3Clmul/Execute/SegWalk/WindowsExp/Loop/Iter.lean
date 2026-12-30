module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Start

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop: one iteration

Iteration `i` from the head (`HeadAt`): the window's part (`window_run`, to `start`), then the
put's piece over the context there (`Xp`): `ensure(bb + pos + i)` (`pst_ens`, to `Put.ens`), the
put (`Put.put_run`, to `Put.exit`), then `i + 1` (`exit_next`): the head again while
`i + 1 < count`, else the hint loop's next hint (250) with `HandlerNext`.

- `frI`: the put's piece's frame writes: the value at `192(%rsp)`, `i + 1` at `24`, the bits'
  base at `812`;
- `iter_head`: the iteration as a whole.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre gE frIn_of lookup_none
  keptGh)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg putEachSeg_own kept)
open ProverX64V3Clmul.Execute.WindowArith (add32_eval u32_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- The put's piece's frame writes: the value at `192(%rsp)`, `i + 1` at `24`, the bits' base at
`812`. -/
def frI : List (Nat × Nat) := [(192, 24), (24, 8), (812, 4)]

end

public section

theorem frI_ok : ∀ q ∈ frI, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

theorem limC_frI : ∀ q ∈ limC, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ Put.fr := by decide

theorem limNX_frI : ∀ q ∈ limN ++ limX, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ frI := by decide

theorem limN_frI : ∀ q ∈ limN, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ frI := by decide

/-- The put's piece's writes are the handler's. -/
theorem frI_fw {c : HCtx} {p : BitVec 64} (h : PutEach.frameW c frI p) : fw c p := by
  rcases h with h | ⟨r, hr, hin⟩
  · exact .inl h
  · simp only [frI, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine .inr ⟨(192, 104), by simp [fwRs], ?_⟩
      dsimp only at hin ⊢
      unfold InRange at hin ⊢
      omega
    · exact .inr ⟨(24, 8), by simp [fwRs], hin⟩
    · exact .inr ⟨(812, 4), by simp [fwRs], hin⟩

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV} {i : Nat}
  {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr} {m : MachineData}

/-- The cell `bb + pos + i` below `MAX_CELLS`. -/
theorem cell_lt (L : LCtx ρ k c s1 V) (hi : i < V.count) : V.base + i < 2 ^ 28 := by
  have := L.cells
  unfold maxCells at this
  simp only [LV.base]
  omega

/-- **The put's piece's facts** for the frame writes `fr`. -/
theorem lpreP (L : LCtx ρ k c s1 V) (hi : i < V.count) {s : SegMem GPow}
    (HX : HFrame (c.at σ' h' s tb' m)) {fr : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800) : LPre (Xp c σ' h' s tb' m V i) fr [] where
  toHFrame := HX
  ex := loopEx_ok
  tlt := cell_lt L hi
  frIn := frIn_of HX hfr
  osOk := by simp

/-! ## `ensure` -/

/-- **`ensure(bb + pos + i)`**: from the put's entry `pstart` to `Put.ens`, the value at
`192(%rsp)`, `used` stored. -/
theorem pst_ens {s : SegMem GPow} (hp : On ρ k (c.at σ' h' s tb' m)) (L : LCtx ρ k c s1 V) (hi : i < V.count)
    (H : LPre (Xp c σ' h' s tb' m V i) Put.fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 8 (Out (c.at σ' h' s tb' m)) NoH pstart
      (PF (Xp c σ' h' s tb' m V i) Put.fr s fun _ ↦ True) g st) :
    Eventually ρ.tr
      (AtP k (Xp c σ' h' s tb' m V i) Put.ens (PN (Xp c σ' h' s tb' m V i) Put.fr)) st := by
  set X := Xp c σ' h' s tb' m V i with hX
  have hg : Gh X g := hA.p.1
  have ho := lgh hg
  have hc := cell_lt L hi
  have hpos : V.pos < 2 ^ 32 := by have := L.cells; unfold maxCells at this; omega
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  refine hp.walk hA (run_cut hp hA.p) wSt ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  set env := pstart.envAt k g st.data with henv
  -- The cell `i + bb + pos` (`u32`s).
  have hcell : cellS.eval env = BitVec.ofNat 64 (V.base + i) := by
    have hbb : i + V.bb + V.pos < 2 ^ 32 := by simp only [LV.base] at hc; omega
    have h1 := add32_eval (env := env) (e1 := .var 50) (e2 := .var 54) ho.i ho.bb (by omega)
    have h2 := add32_eval (env := env) (e1 := .bin .add .W32 (.var 50) (.var 54)) (e2 := u32v 59)
      h1 (u32_eval (env := env) (e := .var 59) ho.pos hpos) hbb
    rw [show cellS = .bin .add .W32 (.bin .add .W32 (.var 50) (.var 54)) (u32v 59) from rfl, h2]
    congr 1
    show i + V.bb + V.pos = V.bb + V.pos + i
    omega
  have h33 : gOf σSE env 33 = BitVec.ofNat 64 X.t := hcell
  have h47 : gOf σSE env 47 = BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
    have hx : (Sym.bin .add .W64 cellS (.lit 1)).eval env = BitVec.ofNat 64 (V.base + i + 1) := by
      show BinOp.apply .add .W64 (cellS.eval env) (BitVec.ofNat 64 1) = _
      rw [hcell]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
    exact PutKit.usedS_eval hx hg.used (by show V.base + i + 1 < 2 ^ 64; omega) hu
  -- The kit's ghosts: the value's zero lanes, the cell.
  have hg' : Gh X (gOf σSE env) := by
    refine hg.of_eq (fun j hj ↦ ?_) loopEx_ok
    by_cases h3 : j = 31 ∨ j = 32 ∨ j = 33
    · rcases h3 with rfl | rfl | rfl
      · rw [hg.v1]
        show BitVec.ofNat 64 0 = (V.f i).c1.lane.toBitVec
        exact BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_ofNat, Nat.zero_mod]
          exact (f_lanes (V := V) (i := i)).1.symm)
      · rw [hg.v2]
        show BitVec.ofNat 64 0 = (V.f i).c2.lane.toBitVec
        exact BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_ofNat, Nat.zero_mod]
          exact (f_lanes (V := V) (i := i)).2.symm)
      · rw [h33, hg.t]
    · have h47' : j ≠ 47 := by
        rcases (show j ∈ keptGh ∨ 50 ≤ j from hj) with hj | hj
        · intro h; subst h; simp [keptGh] at hj
        · omega
      simp only [gOf, sv, σSE, List.lookup, beq_eq_false_iff_ne.2 (show j ≠ 31 by omega),
        beq_eq_false_iff_ne.2 (show j ≠ 32 by omega), beq_eq_false_iff_ne.2 (show j ≠ 33 by omega),
        beq_eq_false_iff_ne.2 h47', Option.getD_none]
      rfl
  exact .done _ (PutKit.ens_leaf H (A := pstart) (B := Put.ens) (limF := limC) rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl (by simp [Put.ens, Put.mkCut, Put.usedW]) hA id ok_SE.1 ok_SE.2 limC_frI
    hg' h47 hm hpc)

/-! ## After `put` -/

/-- A put's piece's machine at `exit`, its writes widened to `frI`. -/
theorem px_frI {X : PCtx} {g : Nat → BitVec 64} {d : MachineData} (h : PX X Put.fr g d) :
    PF X frI (X.d.s.put X.t X.v) (fun _ ↦ True) g d := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hq⟩ := h
  refine ⟨hg, hdf, σ2, h2, tb2, hs.mono fun p hp ↦ ?_, hq⟩
  rcases hp with hp | hp | ⟨q, hq, hin⟩
  · exact .inl hp
  · exact .inr (.inl hp)
  · simp only [Put.fr, List.mem_singleton] at hq
    subst hq
    exact .inr (.inr ⟨(192, 24), List.mem_cons_self, hin⟩)

/-- **From the put's end**: `i + 1`, to the head (`next`) while `i + 1 < count`, else to the next
hint (`exitN`); the put's piece's writes `frI`. -/
theorem exit_next {s : SegMem GPow} (hp : On ρ k (c.at σ' h' s tb' m)) (L : LCtx ρ k c s1 V) (hi : i < V.count)
    (H : LPre (Xp c σ' h' s tb' m V i) frI []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 8 (Out (c.at σ' h' s tb' m)) NoH Put.exit (PX (Xp c σ' h' s tb' m V i) Put.fr)
      g st) :
    Eventually ρ.tr (fun st' ↦
      (i + 1 < V.count ∧ ∃ g', At2 k m 8 (Out (c.at σ' h' s tb' m)) NoH next
        (fun g m' ↦ PF (Xp c σ' h' s tb' m V i) frI (s.put (V.base + i) (V.f i)) (fun _ ↦ True) g m' ∧
          g 63 = BitVec.ofNat 64 (i + 1)) g' st') ∨
      (i + 1 = V.count ∧ ∃ g', At2 k m 8 (Out (c.at σ' h' s tb' m)) NoH exitN
        (PF (Xp c σ' h' s tb' m V i) frI (s.put (V.base + i) (V.f i)) fun _ ↦ True) g' st')) st := by
  set X := Xp c σ' h' s tb' m V i with hX
  have hg : Gh X g := hA.p.1
  have ho := lgh hg
  have hc32 := L.cnt32
  set env := Put.exit.envAt k g st.data with henv
  have hso : (s.put (V.base + i) (V.f i)).seg.own = X.d.s.seg.own :=
    (ProverAsm.Model.Segments.SegMem.put_grows _ _ _).1
  have eC : (SBool.cmp .eq .W32 (.bin .add .W32 (.var 50) (.lit 1)) (u32v 55)).eval env =
      decide (i + 1 = V.count) := by
    have h1 : (Sym.bin .add .W32 (.var 50) (.lit 1)).eval env = BitVec.ofNat 64 (i + 1) :=
      add32_eval (env := env) (e1 := .var 50) (e2 := .lit 1) ho.i rfl (by omega)
    have h2 : (u32v 55).eval env = BitVec.ofNat 64 V.count :=
      u32_eval (env := env) (e := .var 55) ho.cnt hc32
    show CmpOp.apply .eq .W32 ((Sym.bin .add .W32 (.var 50) (.lit 1)).eval env)
      ((u32v 55).eval env) = _
    rw [h1, h2]
    simp only [CmpOp.apply, low, Width.bits]
    by_cases h : i + 1 = V.count
    · rw [h]; simp
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      intro e'
      have := congrArg BitVec.toNat e'
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
  refine hp.walk hA (run_cut hp hA.p) wX ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `i + 1 = count`: the next hint.
    have h : (SBool.cmp .eq .W32 (.bin .add .W32 (.var 50) (.lit 1)) (u32v 55)).eval env = true :=
      hcd.1
    rw [eC] at h
    have hg0 : Gh X (gOf [] env) := hg.over loopEx_ok (lookup_none (ks := []) rfl (by decide))
    exact .done _ (.inr ⟨of_decide_eq_true h, _, PutKit.frame_leaf H (A := Put.exit) (B := exitN)
      (restA := []) rfl rfl hA (P' := PF X frI (s.put (V.base + i) (V.f i)) fun _ ↦ True) px_frI
      hso (σ := []) (lim := limN ++ limX) (p := 2) ok_XE.1 ok_XE.2 limNX_frI hg0 hm hpc
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id⟩)
  · -- The head again with `i + 1`.
    have h : (SBool.cmp .eq .W32 (.bin .add .W32 (.var 50) (.lit 1)) (u32v 55)).eval env = false :=
      hcd.1
    rw [eC] at h
    have hne : i + 1 ≠ V.count := of_decide_eq_false h
    have hgN : Gh X (gOf σXN env) := gh_over rfl hg (ks := [63]) rfl (by decide)
    have h63 : gOf σXN env 63 = BitVec.ofNat 64 (i + 1) :=
      add32_eval (env := env) (e1 := .var 50) (e2 := .lit 1) ho.i rfl (by omega)
    exact .done _ (.inl ⟨by omega, _, PutKit.frame_leaf H (A := Put.exit) (B := next)
      (restA := []) rfl rfl hA
      (P' := fun g m' ↦ PF X frI (s.put (V.base + i) (V.f i)) (fun _ ↦ True) g m' ∧
        g 63 = BitVec.ofNat 64 (i + 1)) px_frI hso (σ := σXN) (lim := limN) (p := 2) ok_XN.1
      ok_XN.2 limN_frI hgN hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) fun hP ↦ ⟨hP, h63⟩⟩)

/-! ## The iteration -/

/-- The put's piece's end, at the next hint or the head: the handler's end over the context at
`start` (`ObsKit.next_done`), the machine stepped to one more write. -/
theorem iter_end {E : Cut2} (hErs : E.rs = PutKit.rs) (hrsp : E.S.reg .rsp = some (.ptr 0 8))
    (h15 : E.S.reg .r15 = some (.var 15)) (hD : ObsKit.DirtyIn E.dirty frI = true)
    (L : LCtx ρ k c s1 V) {st1 : MachineState}
    (S : StartAt k c (putEachSeg s1 V.base V.f i) V i st1)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
      (putEachSeg s1 V.base V.f i) tb' c.m0 st1.data)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ g d, P g d → PF (Xp c σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data V i) frI
      ((putEachSeg s1 V.base V.f i).put (V.base + i) (V.f i)) (fun _ ↦ True) g d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k st1.data 8 (Out (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data)) NoH E P g
      st) :
    HandlerEnd (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data)
        (PutEach.frameW (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data) frI) kept st.data ∧
      HandlerEnd c (fw c) kept st.data ∧ PutStep c s1 V.base V.f (i + 1) st.data := by
  have HF := L.H.toHFrame
  have HX : HFrame (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data) :=
    HFrame.at HF hs S.rsp S.df ((putEachSeg_own i).trans L.rng.1)
  have hown : s1.seg.own = c.s.seg.own := L.rng.1
  have hB' := PutKit.at2_withP hB (hP g st.data hB.p)
  have HE := (ObsKit.next_done (X := Xp c σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data V i) HX
    (frIn_of HX frI_ok) hErs hrsp h15 hD hB').toHandlerEnd
  refine ⟨HE, ⟨HE.rsp, fun r hr ↦ ?_, HE.df, fun p hp hn ↦
    (HE.keep p hp fun h ↦ hn (frI_fw h)).trans (S.keep p hp hn)⟩,
    PutKit.PutStep.of_stepped HF hown hs S.rsp
      (Xp c σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data V i) rfl (frIn_of HX frI_ok)
      hB'.p.2.2⟩
  refine (HE.saved r hr).trans ?_
  simp only [kept, List.mem_singleton] at hr
  subst hr
  exact S.r15

/-- **At the head after `i + 1` windows**, from the put's piece at `next`. -/
theorem head_next_of (L : LCtx ρ k c s1 V) (hi : i < V.count) {st1 : MachineState}
    (S : StartAt k c (putEachSeg s1 V.base V.f i) V i st1)
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
      (putEachSeg s1 V.base V.f i) tb' c.m0 st1.data)
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k st1.data 8 (Out (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data)) NoH next
      (fun g m' ↦ PF (Xp c σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data V i) frI
        ((putEachSeg s1 V.base V.f i).put (V.base + i) (V.f i)) (fun _ ↦ True) g m' ∧
        g 63 = BitVec.ofNat 64 (i + 1)) g st) :
    HeadAt k c s1 V (i + 1) st := by
  have HF := L.H.toHFrame
  have HX : HFrame (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data) :=
    HFrame.at HF hs S.rsp S.df ((putEachSeg_own i).trans L.rng.1)
  obtain ⟨HE, HC, hstep⟩ := iter_end (E := next) rfl rfl rfl (by decide) L S hs
    (fun _ _ h ↦ h.1) hB
  obtain ⟨⟨hg, -, -⟩, h63⟩ := hB.p
  have ho := lgh hg
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800) (hav : ∀ r ∈ frI, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
      (hv : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) n v) ↦
    PieceFrame.kept_fw (c := c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data) HX HE.keep
      frI_ok hon hav hv
  have hi32 : i + 1 < 2 ^ 32 := by have := L.cnt32; omega
  refine
    { pc := hB.pc
      rsp := HC.rsp
      df := HC.df
      rbp := ?_
      r15 := HC.saved .r15 (by simp [kept])
      segW := ?_
      iW := frame_word (X := Xp c σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data V i) (rest := [])
        (B := next) rfl hB hg (off := 32) (v := .var 63) (by decide) (by decide)
        (by show (g 63).toNat = _; rw [h63]; exact toNat_ofNat_lt (by omega)) (by omega)
      qW := kw (o := 32) (by decide) (by decide) S.qW
      l0W := kw (o := 48) (by decide) (by decide) S.l0W
      l1W := kw (o := 56) (by decide) (by decide) S.l1W
      bbW := kw (o := 144) (by decide) (by decide) S.bbW
      cntW := kw (o := 160) (by decide) (by decide) S.cntW
      keep := HC.keep
      step := hstep }
  · show st.data.regs.get64 .rbp = _
    rw [hB.m.regs .rbp (.var 53) (by decide)]
    exact ho.l2
  · have := kw (o := 0) (n := 8) (by decide) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact S.segW)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **One iteration from the head**: to the head after `i + 1` windows, or after the last to the
hint loop's next hint with `HandlerNext`, or a stop entry. -/
theorem iter_head (L : LCtx ρ k c s1 V) (hi : i < V.count) {st : MachineState}
    (hA : HeadAt k c s1 V i st) :
    Eventually ρ.tr (fun st' ↦ (i + 1 < V.count ∧ HeadAt k c s1 V (i + 1) st') ∨
      (i + 1 = V.count ∧ st'.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 V.base V.f V.count) st'.data) ∨ ρ.Stp st') st := by
  have HF := L.H.toHFrame
  have B : IB V i := ⟨hi, L.w64, L.win, L.cnt32⟩
  have hown : (putEachSeg s1 V.base V.f i).seg.own = c.s.seg.own := (putEachSeg_own i).trans L.rng.1
  have hpos : V.pos < 2 ^ 32 := by have := L.cells; unfold maxCells at this; omega
  refine (window_run L.hp HF B hown (head_at L hA)).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨_, hS⟩ | h1
  · have S := start_of L hi hS
    obtain ⟨σ', h', tb', hs⟩ := S.step
    have hx := L.hp.at L.H.sites hs (L.rng.trans (putEachSeg_ranges i))
      (L.room.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses s1 _ (by have := L.cells; show V.bb + V.pos + i ≤ _; omega)))
    have HX : HFrame (c.at σ' h' (putEachSeg s1 V.base V.f i) tb' st1.data) :=
      HFrame.at HF hs S.rsp S.df ((putEachSeg_own i).trans L.rng.1)
    have LP := lpreP (σ' := σ') (h' := h') (tb' := tb') (m := st1.data) L hi HX (fr := Put.fr)
      (by decide)
    refine (pst_ens hx L hi LP (pstart_at HX S hpos)).bindR fun st2 hN ↦ ?_
    refine (Put.put_run hx L.hO L.hG L.hSp { LP with v1 := f_lanes.1, v2 := f_lanes.2 } hN).bindR
      fun st3 h3 ↦ ?_
    rcases h3 with ⟨_, hE⟩ | h3
    · refine (exit_next hx L hi (lpreP L hi HX frI_ok) hE).monoR fun st' h ↦ ?_
      rcases h with ⟨hlt, _, hB⟩ | ⟨heq, _, hB⟩
      · exact .inl ⟨hlt, head_next_of L hi S hs hB⟩
      · obtain ⟨-, HC, hstep⟩ := iter_end (E := exitN) rfl rfl rfl (by decide) L S hs
          (fun _ _ h ↦ h) hB
        exact .inr (.inl ⟨heq, hB.pc, ⟨HC, by rw [← heq]; exact hstep⟩⟩)
    · exact .done _ (.inr (.inr h3))
  · exact .done _ (.inr (.inr h1))

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
