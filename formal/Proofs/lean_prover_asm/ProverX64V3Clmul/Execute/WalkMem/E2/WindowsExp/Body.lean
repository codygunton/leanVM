module

public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Window
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell

/-!
# `walk::<Mem>`'s `WindowsExp` handler (x86-64): the loop's body

From the loop's head (`AtLoop t`, 1927): `window_step` computes window `t`'s word into RBP (2007,
`AtWin`); `w2007` stages it at `1024(%rsp)` (`0` at `1032` and `1040`) and goes to the put's lookup
(2017, the cell `bb + at + t` below `used`) or its `Mem::grow` (2073); the inlined put (`put_cell` of
`putW`) ends in a stop, the error exit, or a continuation (2050, RDX `bb` reloaded, or 2088), whose
walk counts `t + 1` and goes back to the head or on to the hint loop (242). `body_step`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (Mem maxCells putEach window)
open LeanVM.Parameters (E K g ofK)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt alignW_ok slot_off144
  putEach_error_le)
open ProverX64V3Clmul.Execute.GPowLoop (keeps reg_of_keeps)
open ProverX64V3Clmul.Execute.WindowArith (window_eq_part mul32_eval)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `width = 0`. -/
theorem widthZC_eval {w : Nat} (h : env.load 5 16 4 = BitVec.ofNat 64 w) (hw : w < 2 ^ 32) :
    widthZC.eval env = decide (w = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 5 16 4) (env.load 5 16 4))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h0 : w = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- `used ≤ a`, the cell `cellW`. -/
theorem growW_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : cellW.eval env = BitVec.ofNat 64 a) (hcl : a < 2 ^ 64) :
    growW.eval env = decide (used ≤ a) := by
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) (cellW.eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) (cellW.eval env)) = _
  rw [hc, hu]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl]
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- `t + 1` is not `count` (slot `424`). -/
theorem nextW_eval {t count : Nat} (h : env.regs .r14 = BitVec.ofNat 64 t)
    (hn : env.load 0 432 4 = BitVec.ofNat 64 count) (ht : t + 1 < 2 ^ 32) (hnl : count < 2 ^ 32) :
    nextW.eval env = !decide (count = t + 1) := by
  show (!CmpOp.apply .eq .W32 (BinOp.apply .add .W32 (env.regs .r14) (BitVec.ofNat 64 1))
    (env.load 0 432 4)) = _
  have e : BinOp.apply .add .W32 (env.regs .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) :=
    add32_eval (e1 := .reg .r14) (e2 := .lit 1) h rfl ht
  rw [e, hn]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases he : count = t + 1
  · subst he; simp
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **One window's word**: from the loop's head at window `t`, a stop or `AtWin t`. -/
theorem window_step (hpl : Placed ExecuteMem.code k) {value : Nat}
    {dest : LeanVM.Prover.Exec.BitsDest} {W : Win}
    (H : HintPre c s L i n hp sp (.windowsExp value dest W.pos W.start W.width W.count) sid m)
    (hWh : W.h = hintAt hp i) (hw64 : W.width ≤ 64) (hend : W.start + W.width * W.count ≤ 192)
    {t : Nat} {st : MachineState} (hA : AtLoop c k s L m W t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ AtWin c k s L m W t st') st := by
  obtain ⟨hpc, ht, hC⟩ := hA
  have hF : windowsExpFields m.dmem (hintAt hp i) value dest W.pos W.start W.width W.count :=
    H.hint.1
  have hmono : W.width * t + W.width ≤ W.width * W.count := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  have hcLt : W.count < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2.2.1; simpa using this
  obtain ⟨s', hon, hstep, -, -, -, -, -, -, -, -, -, -, -, h14⟩ := id hC
  set env := c.env st.data [(W.h, 40)] [5] 0 with henv
  have hb5 : env.regions[5]? = some (W.h, 40) := rfl
  have hwf : env.WFRo := hon.env_wf_ro (by rw [hWh]; exact H.ex_ok hstep hon)
    (fun j hj ↦ by simp at hj; subst hj; simp)
  have hm : Match env sLoop st.data := core_match hC (alignW_ok hon)
  have hint : ∀ {o v : Nat}, WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) 4 v → o + 4 ≤ 40 →
      env.load 5 o 4 = BitVec.ofNat 64 v := fun hw ho ↦
    load_of_wordAt (Env.base_eq hb5) (by rw [hWh]; exact H.word_kept hstep hon hw ho)
  have hpos := hint hF.2.1 (by decide)
  have hst := hint hF.2.2.1 (by decide)
  have hwd := hint hF.2.2.2.1 (by decide)
  have hwz := widthZC_eval hwd (by omega)
  obtain ⟨hm0, hrsp0, hbp0, hr150, hk0, hm1, hrsp1, hax1, hsi1, hcx1, hr91, hk1⟩ := w1927_leaf
  refine walk_then hpl w1927 hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1', ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `width = 0`: the window `0`.
    have h' : widthZC.eval env = true := hc1
    rw [hwz] at h'
    have h0 : W.width = 0 := of_decide_eq_true h'
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1' hm0 hrsp0
    refine .done _ (.inr ⟨hpc1, Core.quiet H.on hC hd1 hr1 hdf1 (reg_of_keeps hm1' hk0 (by simp))
      (reg_of_keeps hm1' hk0 (by simp)) (reg_of_keeps hm1' hk0 (by simp)), ?_,
      (hm1'.regs .r15 _ hr150).trans hpos⟩)
    rw [show reg st1.data .rbp = _ from hm1'.regs .rbp _ hbp0]
    show BitVec.ofNat 64 1 = BitVec.ofNat 64 (ofK (g ^ window W.v W.start W.width t)).c0.lane.toNat
    rw [window_eq_part, h0]
    rfl
  · -- The window's bits from bit `0`.
    have h' : widthZC.eval env = false := hc1
    rw [hwz] at h'
    have h0 : W.width ≠ 0 := of_decide_eq_false h'
    obtain ⟨hd1, hr1, hdf1, -⟩ := hon.leaf_quiet hwf hm1' hm1 hrsp1
    have hC1 := Core.quiet H.on hC hd1 hr1 hdf1 (reg_of_keeps hm1' hk1 (by simp))
      (reg_of_keeps hm1' hk1 (by simp)) (reg_of_keeps hm1' hk1 (by simp))
    have hwt : W.width * t < 2 ^ 32 := by omega
    refine bits_run hpl H hWh hw64 ht hend 0 st1 ⟨hpc1, hC1, by omega, hm1'.regs .rax _ hax1,
      hm1'.regs .rsi _ hsi1, (hm1'.regs .rcx _ hcx1).trans hwd, ?_⟩
    rw [show reg st1.data .r9 = _ from hm1'.regs .r9 _ hr91]
    exact add32_eval hst (mul32_eval hwd (show (Sym.reg .r14).eval env = _ from h14) (by omega)
      (by omega) hwt) (by omega)

/-- **After a window's put** (a continuation `i0` of the put, its walk to the head or to 242):
the head at `t + 1`, or the handler's end with `count = t + 1`. -/
theorem next_step (hpl : Placed ExecuteMem.code k) {i0 : Nat} {S0 S1 : SState}
    (hw : run ExecuteMem.code jt [1927, 242] i0 BitDecompose.sNone =
      some [⟨[(nextW, true)], S0, .at 1927⟩, ⟨[(nextW, false)], S1, .at 242⟩])
    (h0 : S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
      S0.reg .r14 = some (.bin .add .W32 (.reg .r14) (.lit 1)) ∧ keeps [.rbx] S0 = true)
    (h1 : writesWithin S1 endLim = true ∧ S1.reg .rsp = some (.ptr 0 8))
    {W : Win} {t : Nat} (ht : t < W.count) (hcLt : W.count < 2 ^ 32) {s'' : LS}
    {st2 : MachineState} (hpc : st2.pc = Host.addrOf (k + i0)) (hon0 : On c s L m)
    (hon2 : On c s'' L st2.data) (hst2 : Step c s s'' [] m st2.data)
    (kl2 : KeepsLocals c true m st2.data)
    (hput2 : putEach W.x0 (W.bb + W.pos) (t + 1) W.f = .ok s''.mem) (hr2 : s''.r = s.r)
    (hsame2 : Same s s'')
    (w112 : WordAt st2.data.dmem (c.slot 112) 8 W.v.c0.lane.toNat)
    (w120 : WordAt st2.data.dmem (c.slot 120) 8 W.v.c1.lane.toNat)
    (hbx : reg st2.data .rbx = BitVec.ofNat 64 W.v.c2.lane.toNat)
    (w96 : WordAt st2.data.dmem (c.slot 96) 8 W.h.toNat)
    (w720 : WordAt st2.data.dmem (c.slot 720) 8 W.bb)
    (w424 : WordAt st2.data.dmem (c.slot 424) 4 W.count)
    (h14 : reg st2.data .r14 = BitVec.ofNat 64 t)
    (hdx : ∀ st3 : MachineState, Match (c.env st2.data [] [] 0) S0 st3.data →
      reg st3.data .rdx = BitVec.ofNat 64 W.bb) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m W (t + 1) st' ∨
      EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f) st') st2 := by
  obtain ⟨hm0, hrsp0, hr140, hk0⟩ := h0
  set env := c.env st2.data [] [] 0 with henv
  have hwf : env.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
  have hm : Match env BitDecompose.sNone st2.data :=
    hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hcond := nextW_eval (show env.regs .r14 = _ from h14) (E3.slot_load w424) (by omega) hcLt
  have hff : frameFree true [] endLim = true := by decide
  refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hc3, _⟩, hpc3⟩ ↦ ?_, trivial⟩
  · -- Windows left: the head at `t + 1`.
    have h' : nextW.eval env = true := hc3
    rw [hcond] at h'
    have hne : W.count ≠ t + 1 := by simpa using h'
    obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf hm3 hm0 hrsp0
    refine .done _ (.inl ⟨hpc3, by omega, s'', hon3, Step.trans hon0 hon2 hst2 (Step.of_fixed hon2
      (fun p hp ↦ by rw [hd3]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd3])
      (fun _ hp ↦ hp.elim)), fun p hp ↦ by rw [hd3]; exact kl2 p hp, hput2, hr2, hsame2,
      hd3 ▸ w112, hd3 ▸ w120, (reg_of_keeps hm3 hk0 (by simp)).trans hbx, hd3 ▸ w96, hd3 ▸ w720,
      hd3 ▸ w424, hdx st3 hm3, ?_⟩)
    rw [show reg st3.data .r14 = _ from hm3.regs .r14 _ hr140]
    exact add32_eval (e1 := .reg .r14) (e2 := .lit 1) (show env.regs .r14 = _ from h14) rfl
      (by omega)
  · -- The last window: the hint loop.
    have h' : nextW.eval env = false := hc3
    rw [hcond] at h'
    have he : W.count = t + 1 := by simpa using h'
    obtain ⟨hon3, kl3, hst3⟩ := hon2.leaf hwf hm3 h1.2 h1.1 hff
    refine .done _ (.inr (.inl ⟨kl2.trans kl3, .inl ⟨hpc3, s'', hon3,
      Step.trans hon0 hon2 hst2 hst3, ?_, hr2, hsame2⟩⟩))
    rw [he]; exact hput2

/-- **The loop's body**: from the head at window `t`, the head at `t + 1` or the handler's end. -/
theorem body_step (hputc : PutCellOk) (hpl : Placed ExecuteMem.code k)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {value : Nat} {dest : LeanVM.Prover.Exec.BitsDest} {W : Win}
    (H : HintPre c s L i n hp sp (.windowsExp value dest W.pos W.start W.width W.count) sid m)
    (hWh : W.h = hintAt hp i) (hw64 : W.width ≤ 64) (hend : W.start + W.width * W.count ≤ 192)
    (hbb : W.bb + W.pos + W.count ≤ maxCells) (t : Nat) (st : MachineState)
    (hA : AtLoop c k s L m W t st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m W (t + 1) st' ∨
      EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f) st') st := by
  have ht := hA.2.1
  have hcLt : W.count < 2 ^ 32 := by unfold maxCells at hbb; omega
  have hon0 := H.on
  refine (window_step hpl H hWh hw64 hend hA).bind fun st1 h1 ↦ ?_
  rcases h1 with hstop | ⟨hpc1, hC1, hrbp1, hr151⟩
  · exact .done _ (.inr (.inr hstop))
  obtain ⟨s', hon, hstep, kl, hput, hr, hsame, w112, w120, hbx, w96, w720, w424, hrdx, h14⟩ :=
    id hC1
  have hnw := hon.frame_noWrap
  have Hh := hon.held
  set a := W.bb + W.pos + t with ha
  have haM : a < maxCells := by omega
  have ha32 : a < 2 ^ 32 := by unfold maxCells at haM; omega
  have hul : s'.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  set env := c.env st1.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env BitDecompose.sNone st1.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hcell : cellW.eval env = BitVec.ofNat 64 a := by
    have := add32_eval (env := env) (e1 := .reg .rdx) (e2 := .bin .add .W32 (.reg .r14) (.reg .r15))
      (show env.regs .rdx = _ from hrdx)
      (add32_eval (e1 := .reg .r14) (e2 := .reg .r15) (show env.regs .r14 = _ from h14)
        (show env.regs .r15 = _ from hr151) (by omega)) (by omega)
    rw [show W.bb + (t + W.pos) = a by omega] at this
    exact this
  have hgrow := growW_eval (E3.mem_load (o := 736) Hh.mem.mem.used) hul hcell (by omega)
  obtain ⟨hww, hff, hw0, hw8, hw16, hrsp2, hr152, hr132, hk2⟩ := w2007_leaf
  have e1 : (W.f t).c1.lane.toNat = 0 := rfl
  have e2 : (W.f t).c2.lane.toNat = 0 := rfl
  -- At the put's start (2017 or 2073).
  have key : ∀ st2 : MachineState, Match env w2007.S0 st2.data →
      ((st2.pc = Host.addrOf (k + putW.iL) ∧ a < s'.mem.used) ∨
        (st2.pc = Host.addrOf (k + putW.iG) ∧ s'.mem.used ≤ a)) →
      Eventually (step1 Host.exe) (fun st' ↦ AtLoop c k s L m W (t + 1) st' ∨
        EndAt c k s L m (putEach W.x0 (W.bb + W.pos) W.count W.f) st') st2 := by
    rintro ⟨d1, pc1⟩ hm1 hi
    obtain ⟨hon1, kl1, hst1⟩ := hon.leaf hwf hm1 hrsp2 hww hff
    have hreg : ∀ x e, w2007.S0.reg x = some e → reg d1 x = e.eval env := fun x e hx ↦
      hm1.regs x e hx
    have hv : WordE d1.dmem (c.slot putW.q) (W.f t) := by
      refine ⟨?_, ?_, ?_⟩
      · have := Match.slotWord hm1 hb0 (o := 1024) (by decide) hw0
        rwa [show (Sym.reg .rbp).eval env = _ from hrbp1, E1.toNat_ofNat_lt (UInt64.toNat_lt _)]
          at this
      · have := Match.slotWord hm1 hb0 (o := 1032) (by decide) hw8
        rw [show putW.q = 1024 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          BitDecompose.slot_add' c 1024 8, e1]; exact this
      · have := Match.slotWord hm1 hb0 (o := 1040) (by decide) hw16
        rw [show putW.q = 1024 from rfl, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          BitDecompose.slot_add' c 1024 16, e2]; exact this
    have hr15 : reg d1 .r15 = BitVec.ofNat 64 a := (hreg _ _ hr152).trans hcell
    have hr13 : reg d1 .r13 = c.ma := (hreg _ _ hr132).trans ((eval_ptr
      (c.env_base_fixed st1.data [] [] 0 (j := 2) rfl) 0).trans (BitVec.add_zero _))
    have hrbp : reg d1 .rbp = BitVec.ofNat 64 (W.f t).c0.lane.toNat :=
      (reg_of_keeps hm1 hk2 (by simp)).trans hrbp1
    have hrbx : reg d1 .rbx = BitVec.ofNat 64 W.v.c2.lane.toNat :=
      (reg_of_keeps hm1 hk2 (by simp)).trans hbx
    have hr14 : reg d1 .r14 = BitVec.ofNat 64 t := (reg_of_keeps hm1 hk2 (by simp)).trans h14
    have hPS : PutSt c true s L m putW.rs d1 s' d1 :=
      ⟨hon0, hon1, Step.trans hon0 hon hstep hst1, kl.trans kl1,
        ⟨hr, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    -- The slots the loop reads, kept by `w2007` and by the put.
    have keep1 : ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        (w2007Lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
          else decide (q.2.2 ≤ ((fixedSizes ++ ([] : List Region).map (·.2))[q.1]?).getD 0)) = true) →
        WordAt st1.data.dmem (c.slot o) n w → WordAt d1.dmem (c.slot o) n w :=
      fun hle hn' hmiss hw ↦ hon.slot_kept hwf hm1 hww (by simp) hle hn' hmiss hw
    have keep2 : ∀ {st2 : MachineState} {s'' : LS},
        PutSt c true s L m putW.rs d1 s'' st2.data → ∀ {o n w : Nat}, o + 8 + n ≤ frameBytes →
        0 < n → (o + n ≤ 144 ∨ 248 ≤ o) →
        WordAt d1.dmem (c.slot o) n w → WordAt st2.data.dmem (c.slot o) n w :=
      fun {_ _} hPS2 {_ _ _} hle hn' ho hw ↦ wordAt_keep hw fun p hp ↦
        hPS2.frame p (E3.slot_above hnw hle hn' hp) (slot_off144 hnw hle hn' ho hp)
    have k112 := keep1 (o := 112) (by decide) (by decide) (by decide) w112
    have k120 := keep1 (o := 120) (by decide) (by decide) (by decide) w120
    have k96 := keep1 (o := 96) (by decide) (by decide) (by decide) w96
    have k720 := keep1 (o := 720) (by decide) (by decide) (by decide) w720
    have k424 := keep1 (o := 424) (by decide) (by decide) (by decide) w424
    have hput1 : ∀ {i : Nat}, (i = putW.iL ∧ a < s'.mem.used) ∨
        (i = putW.iG ∧ s'.mem.used ≤ a) →
        Eventually (step1 Host.exe) (PutPost c k true s L m putW d1 s' a (W.f t))
          ⟨d1, Host.addrOf (k + i)⟩ := fun hi' ↦
      hputc k hpl c hG hC hSp putW true putW_walks.toPutLookWalks s s' L m d1 hPS a (W.f t) haM
        hr15 hr15 (fun _ ↦ hr13) hv hv hrbp (by rw [e1]; rfl) (by rw [e2]; rfl) _
        (hi'.imp_right fun h ↦ ⟨h.1, h.2, putW_walks⟩)
    have hrun : Eventually (step1 Host.exe) (PutPost c k true s L m putW d1 s' a (W.f t))
        ⟨d1, pc1⟩ := by
      rcases hi with ⟨h, hlt⟩ | ⟨h, hge⟩
      · simp only at h; rw [h]; exact hput1 (.inl ⟨rfl, hlt⟩)
      · simp only at h; rw [h]; exact hput1 (.inr ⟨rfl, hge⟩)
    refine hrun.bind fun st2 hpost ↦ ?_
    rcases hpost with hstop | ⟨hpc2, kl2, s'', eb, f, hon2, hstep2, herr, hfresh, hputE, hks, hes⟩ |
      ⟨-, s'', hPS2, hputO, -, -, hld⟩
    · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, putEach_error_le W.x0 (W.bb + W.pos) W.f (n := t + 1)
        (by rw [putEach_succ, hput]; exact he) (by omega)⟩))))
    · refine .done _ (.inr (.inl ⟨kl2, .inr ⟨hpc2, s'', eb, f, hon2, hstep2, herr, hfresh, ?_, hks,
        hes⟩⟩))
      refine putEach_error_le W.x0 (W.bb + W.pos) W.f (n := t + 1) ?_ (by omega)
      rw [putEach_succ, hput]
      exact hputE
    · -- A continuation: `t + 1`.
      have hput2 : putEach W.x0 (W.bb + W.pos) (t + 1) W.f = .ok s''.mem := by
        rw [putEach_succ, hput]; exact hputO
      obtain ⟨hr2, hks2, hes2, hrh2, hhk2⟩ := hPS2.same
      have m112 := keep2 hPS2 (by decide) (by decide) (by decide) k112
      have m120 := keep2 hPS2 (by decide) (by decide) (by decide) k120
      have m96 := keep2 hPS2 (by decide) (by decide) (by decide) k96
      have m720 := keep2 hPS2 (by decide) (by decide) (by decide) k720
      have m424 := keep2 hPS2 (by decide) (by decide) (by decide) k424
      have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 W.v.c2.lane.toNat :=
        (hPS2.regs .rbx (by simp [putW])).trans hrbx
      have h142 : reg st2.data .r14 = BitVec.ofNat 64 t :=
        (hPS2.regs .r14 (by simp [putW])).trans hr14
      obtain ⟨hm50, hrsp50, hr1450, hk50, hww50, hrsp50'⟩ := w2050_leaf
      obtain ⟨hm88, hrsp88, hr1488, hdx88, hk88, hww88, hrsp88'⟩ := w2088_leaf
      rcases hld with ⟨hpcN, hldN⟩ | hpcN2
      · have hdx2 : reg st2.data .rdx = BitVec.ofNat 64 W.bb :=
          hldN (.rdx, 720) (by simp [putW]) W.bb m720
        have hk50' : keeps [.rbx] w2050.S0 = true := by
          simp only [GPowLoop.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hk50 ⊢
          exact hk50.1
        exact next_step hpl w2050 ⟨hm50, hrsp50, hr1450, hk50'⟩ ⟨hww50, hrsp50'⟩ ht hcLt hpcN hon0
          hPS2.on hPS2.step hPS2.keeps hput2 hr2 ⟨hks2, hes2, hrh2, hhk2⟩ m112 m120 hbx2 m96 m720
          m424 h142 fun st3 hm3 ↦ (reg_of_keeps hm3 hk50 (by simp)).trans hdx2
      · exact next_step hpl w2088 ⟨hm88, hrsp88, hr1488, hk88⟩ ⟨hww88, hrsp88'⟩ ht hcLt hpcN2 hon0
          hPS2.on hPS2.step hPS2.keeps hput2 hr2 ⟨hks2, hes2, hrh2, hhk2⟩ m112 m120 hbx2 m96 m720
          m424 h142 fun st3 hm3 ↦ (hm3.regs .rdx _ hdx88).trans (E3.slot_load m720)
  refine walk_then hpl w2007 hwf ⟨trivial, trivial, trivial⟩ hpc1 hm
    ⟨fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ key st2 hm2 (.inr ⟨hpc2, by
        have h' : growW.eval env = true := hc2
        rw [hgrow] at h'
        simpa using h'⟩),
      fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ key st2 hm2 (.inl ⟨hpc2, by
        have h' : growW.eval env = false := hc2
        rw [hgrow] at h'
        simpa using h'⟩), trivial⟩

#guard_axioms window_step
#guard_axioms next_step
#guard_axioms body_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp
