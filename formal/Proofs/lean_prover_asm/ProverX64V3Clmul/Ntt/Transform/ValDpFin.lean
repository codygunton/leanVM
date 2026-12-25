module

public import ProverX64V3Clmul.Ntt.Transform.ValDpHead
public import ProverX64V3Clmul.Ntt.Transform.ValDpDone
public import ProverX64V3Clmul.Ntt.Transform.ValHoSteps

/-!
# The deep pass's segment, fusing rows

`Call.seg_dpF`: the segment from `c1022` to `c1158` when the plan fuses rows, the counterpart of the hand-over's
(`ValHoSteps`, `ValHoRF`). It is CONDITIONAL. Its premises beyond the callees' contracts, the stack budgets and
`transform`'s call (`Call.Of`):
- `Call.DpOpen`: the entry's facts `TransformPre` does not state; producer lane A's `TransformEntryAt`;
- `Call.DpRoute`: `drain`'s contract for a job that calls the sink, on one of two routes:
  - `lin`: the sink's linearizable branch (`Call.HoLinOk`), `DrainSpecLinearizable` and
    `StepsRealizedOk` at `drain`'s entry. The last waits for the user's Decision 21: the deferred claims call
    `__tls_get_addr`, `__cxa_thread_atexit_impl`, `posix_memalign` and `free`, which the trusted `SegStepIn` does not
    step over. `Call.dp_stepsRealized` gives it from `Call.DpTramp`;
  - `rf`: the sink's race-free branch (`Call.HoRFOk`) and `DrainSpecRaceFree`.
  On both, the claims' footprints are off `twiddle`'s tables; producer `SinkFrames`.

With one thread the kit does not call `drain`, but the statement covers every thread count, so the route is a premise.

- `Call.dp_hinG`: the kit's facts at the head for either route's `drain`;
- `Call.dp_hinLin`, `Call.dp_hinRF`: the two routes;
- `Call.dp_endF`: the end: the window's blocks handed to the sink, the window and the read-only bytes kept.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- **The trampoline's precondition at the deep site, fusing rows**: `TransformPre`'s table buffers and `TrampInLin` for
the deep job (`Call.DpJob`), its stack within the kit's call's. -/
def Call.dpPreIS (c : Call) (Sd : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ ev tb, c.DpTab ev tb ∧ c.TabOk ev tb ∧
    TrampInLin c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell c.j.Inv ((c.dpArgs ev tb).bytes c.J)
      (c.dpReadyS ev tb) c.H c.j.Fresh (fun _ ↦ False) σ l m ∧
    ∀ q, scratch m Sd q → dpK.Stk (c.kctx 0) q

/-- **`drain`'s precondition beyond `DrainPre` at the deep site on the linearizable route** (as `Call.hoPreD`). -/
def Call.dpPreDL (c : Call) (Sd : Nat) (x : HoLinW) (σ : RtState) (l : Nat → BitVec 64 × Nat) (m : MachineData) :
    Prop :=
  ∃ ev tb, c.DpTab ev tb ∧ c.TabOk ev tb ∧
    DrainInLin c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same
      (c.dpPre ev tb) c.j.Inv ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF c.H c.j.Fresh
      (fun _ ↦ False) σ l m ∧
    StepsRealizedOk c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF σ l c.H m ∧
    (∀ q, scratch m (Sd + drainFrame) q → dpK.Stk (c.kctx 0) q) ∧ reg m .rdi = c.pool ∧ 2 ≤ c.T

/-- **`drain`'s precondition beyond `DrainPre` at the deep site on the race-free route** (as `Call.hoPreRF`). -/
def Call.dpPreDR (c : Call) (Sd : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ ev tb, c.DpTab ev tb ∧ c.TabOk ev tb ∧
    DrainInRF c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.j.Inv ((c.dpArgs ev tb).bytes c.J)
      (c.dpReadyS ev tb) c.H c.j.Fresh (fun _ ↦ False) σ l m ∧
    (∀ q, scratch m (Sd + drainFrame) q → dpK.Stk (c.kctx 0) q) ∧ reg m .rdi = c.pool ∧ 2 ≤ c.T

/-- The memory the runtime could hand out at a head is among `Fresh` (`TransformPre`). -/
theorem Call.dp_rtFresh (h : Pre c) {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : MachineData} (hdn : c.DoneAt bs σc lines d) : ∀ p, RtMem σc c.T lines d.dmem p → c.j.Fresh p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFr, -⟩ := h.pre
  exact fun p hp ↦ hFr p (hdn.rtMem hp)

/-- **The job's bytes at the head** (`drainInLin_of_head`'s `hJ`). -/
theorem Call.dp_jobBytes (h : Pre c) (hS : fsz + 8 ≤ c.S) (hs4 : c.SlotR4) {ev tb : BitVec 64} (hok : c.TabOk ev tb)
    {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hdn : c.DoneAt bs σc lines d)
    {w0 : Nat} (hI : HeadInv dpK (c.kctx w0) σc lines d) : ∀ p, (c.dpArgs ev tb).bytes c.J p →
      ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      ((¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := by
  rintro p (hp | ⟨-, hJ⟩)
  · obtain ⟨h1, -, h2⟩ := c.dp_xHead h hS hs4 hok hdn hI hp
    exact ⟨h1, h2⟩
  · obtain ⟨n1, n2⟩ := c.J_kit h hS hdn w0 hJ
    exact ⟨n2, .inl ⟨n1, c.ho_offRt h hs4 hdn _ (.inr hJ)⟩⟩

/-- **The deep pass's dispatch's head, fusing rows, for either of `drain`'s routes**: the kit's facts (`KitIn`) at
`c1022`, given `drain`'s contract at the head (`hdr`) and its precondition at its entry (`hpd`), for `drain`'s
precondition beyond `DrainPre` `PreD`. The inline path (one thread) is the trampoline's contract
(`kit_tramp_linOld`). -/
theorem Call.dp_hinG {k Sd Sw : Nat} (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) (hcomp : c.j.Composes c.J c.H) {x : HoEffW} (hx : c.HoEffOk x)
    (hjob : ∀ ev tb, c.DpTab ev tb → c.DpJob ev tb Sd)
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (hdr : ∀ g st w0, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      c.DoneAt [] (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      (∀ q, c.hoBfD st.data q → ¬ dpK.Stk (c.kctx w0) q ∧
        ¬ (c.kctx w0).X.Shared (c.hoRt st.data).2 st.data.dmem q) →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre Sd c.T (dpK.job (c.kctx w0) c.dpN) c.cell 0 w0 m ∧
          PreD (c.hoRt st.data).1 (c.hoRt st.data).2 m)
        (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
          (c.hoBfD st.data) c.rt (c.hoRt st.data).1 c.T c.sc.tbs c.sc.off (c.hoRt st.data).2 c.dpValK m m'))
    (hpd : ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      HeadInv dpK (c.kctx w0) (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      c.DoneAt [] (c.hoRt st.data).1 (c.hoRt st.data).2 st.data →
      AtDrain dpK k (c.kctx w0) c.dpN Sd st.data st' → PreD (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) :
    KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK PreD (c.dpPreIS Sd) g (g 8) c.rt c.tpX (c.DpHd g) st.data := by
  rw [c.dpBfD_f hfr]
  obtain ⟨⟨-, hb⟩, -, h17, h8, hmem⟩ := hA.p
  have hdp : c.DpAt g := hb.seg.2.2.2.2 rfl
  rw [c.memAt_eq (i := 1022) (by decide)] at hmem
  obtain ⟨⟨_, _, _, -, σ', l', hdn', hJH', hit, -, hro⟩, htabP⟩ := hmem
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  obtain ⟨ev, tb, htab⟩ := h.dpTab
  have hok : c.TabOk ev tb := by
    obtain ⟨ev', tb', hok', -⟩ := htabP
    obtain ⟨rfl, rfl⟩ := nttAt_unique htab.1 hok'.ntt
    exact hok'
  have hH := c.dp_head h hS hfr hO hWF hcomp htab hok hA
  set σc := (c.hoRt st.data).1 with hσc
  set lines := (c.hoRt st.data).2 with hlines
  obtain ⟨w0, hw0', hlt⟩ := hdn.choose_spec.1.2.2.1.1.2.2.1
  have hI : HeadInv dpK (c.kctx w0) σc lines st.data := h.headInv hS rfl dpK_vt hdn hit hro hw0' hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  have hbf : ∀ q, c.hoBfD st.data q → ¬ dpK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q :=
    c.hoBf_kit h hS hdn hJH hH.sk.heapOff w0
  have hBfR := c.hoBf_argR h hO.argJ (fun q hq hm ↦ hO.freshR ev tb htab q hm (.inl hq)) (σc := σc) (lines := lines)
    hH.sk.heapArg
  have hcell := h.cell_off hS (K := dpK) rfl hdn w0
  have hnLt : c.dpN < 2 ^ 64 := hdp.cnt ▸ (g 31).isLt
  have hSi : Sd + 8 ≤ (c.kctx w0).S := by rw [hkS]; unfold drainFrame at hSd; omega
  refine ⟨c.kctx w0, σc, lines, c.dpN, Sd, Sd, Sw,
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt,
      by rw [hkS]; omega, by rw [hkS]; omega, hw, hbf, hdr g st w0 hA hdn hbf,
      fun st' hA' ↦ hpd g st w0 st' hA hI hdn hA',
      c.kit_covR h hS rfl (by decide) hdn hI hbf hBfR h17, c.kit_keepR h hS rfl (by decide) hdn hI hbf hBfR h8⟩,
    ⟨hSi, ?_, fun st' hA' ↦ ⟨ev, tb, htab, hok, trampInH_of_head hI hA' hSi (fun d' hag hk ↦ ?_)
      (fun p hp ↦ (c.dp_jobBytes h hS hO.slotR hok hdn hI p hp).2) hcell (fun _ h ↦ h.elim) (c.dp_rtFresh h hdn),
      fun q hq ↦ scratchRet_stk hI.fr hA'.rsp hSi (scratch_ret hq)⟩, fun hn0 ↦ ?_⟩,
    h, ⟨w0, rfl⟩, rfl, hdn, hJH, hdp, hA.p⟩
  · -- `IN_TASK`'s address: RAX (the dispatcher's block) plus `IN_TASK@DTPOFF`
    show (Sym.bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)).eval _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (dpK.headEnv (c.kctx w0) st.data).regs .rax = st.data.regs.get64 .rax from rfl,
      hA.m.regs .rax _ rfl]
    show g 30 + _ = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
    rw [hdp.tls]
    rfl
  · -- the count: R14, the window's rows by `2^log_task`
    show st.data.regs.get64 .r14 = _
    rw [hA.m.regs .r14 _ rfl]
    exact (ofNat_eq_of_toNat hdp.cnt).symm
  · -- the trampoline's contract
    rintro m ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, ev', tb', htab', _, ⟨⟨a1, a2, a3, a4, a5, a6, a7, -⟩, a8⟩, hstk⟩
    have hjb := hjob ev' tb' htab'
    unfold Call.DpJob at hjb
    rw [← c.dp_jobEq w0 ev' tb'] at hjb
    have ht := kit_tramp_linOld (Bf := c.hoBfD st.data) (Free := c.cellsF) (w0 := w0) (σ := σc) (lines := lines)
      hjb hx.hu hx.hw hnLt (fun q hq ho hl ↦ by
        obtain ⟨b1, -, b2, b3⟩ := c.hoBf_drain h hO.fresh hdn hx.hWJ hx.hB hx.hP q hq ho hl
        exact ⟨b1, b2, b3⟩) h.cellsGot m
      ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9,
        ⟨a1, a2, a3, a4, a5, a6, a7, fun q hq hb ↦ (hbf q hb).1 (hstk q hq)⟩, a8⟩
    refine ht.mono fun _ hpo ↦ hpo.imp_left fun ⟨e1, e2, e3, e4, σ', l', e5, e6, e7⟩ ↦
      ⟨e1, e2, e3, e4, σ', l', e5, e6, ?_⟩
    rw [c.dpValK_f hfr]
    exact JobValOld.mono_stk e7 fun q hq ↦ .inl (hstk q hq)
  · -- the trampoline's precondition's part that the publication keeps
    obtain ⟨p1, p2, p3, p4⟩ := hH.pub w0 d' hag hk
    exact ⟨p1.1.1, fun _ _ ↦ p2 _ (Nat.le_refl _), p3, p4⟩
  · -- no task: no claim
    rw [c.dpValK_f hfr]
    exact ⟨⟨[], [], st.data.dmem, by rw [hn0]; exact Nat.le_refl 0, List.Perm.refl _, hcomp.refl _, fun _ _ ↦ rfl⟩,
      hJH.1, fun b hb' ↦ .inl hb'⟩

/-- **The deep pass's dispatch's head on the linearizable route** (`Call.dp_hinG`): `drain`'s contract from
`Call.dp_drainLin`, its precondition at its entry from `drainInLin_of_head`. -/
theorem Call.dp_hinLin {k Sd Sw : Nat} (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) (hcomp : c.j.Composes c.J c.H) {x : HoLinW} (hx : c.HoLinOk x)
    (hWt : ∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p)
    (hjob : ∀ ev tb, c.DpTab ev tb → c.DpJob ev tb Sd) (hd : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hSR : ∀ ev tb g st w0 st', c.DpTab ev tb →
      At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      AtDrain dpK k (c.kctx w0) c.dpN Sd st.data st' →
      StepsRealizedOk c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
        ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF (c.hoRt st.data).1 (c.hoRt st.data).2 c.H st'.data)
    (hw : FutexWakeSpec Sw) (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) :
    KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK (c.dpPreDL Sd x) (c.dpPreIS Sd) g (g 8) c.rt c.tpX (c.DpHd g)
      st.data := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  refine c.dp_hinG h hfr hO hWF hcomp hx.eff hjob hw hSd hSw (fun g st w0 _ hdn hbf ↦ ?_)
    (fun g st w0 st' hA hI hdn hA' ↦ ?_) g st hA
  · -- `drain`'s contract
    rintro m ⟨hpre, ev, tb, htab, hok, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, -⟩, hsr, hstk, hrdi, hT2⟩
    rw [c.dp_jobEq w0 ev tb] at hpre
    refine (c.dp_drainLin h hfr hO hWF htab hok (hjob ev tb htab) hd hx hWt hdn w0 m ⟨hpre, ⟨a1, a2, a3, a4, a5,
      a6, a7, a8, a9, a10, a11, fun q hq hb ↦ (hbf q hb).1 (hstk q hq), fun q hq hb ↦ (hbf q hb).2
        (.inl (.inl ⟨hT2, hT2, .inl (cnt_pool (p := c.pool) (by rw [← hrdi]; exact hq))⟩))⟩, hsr⟩).mono
      fun _ hpo ↦ hpo.imp_left fun ⟨h1, h2, e1, e2, σ', l', e3, e4, e5⟩ ↦ ⟨h1, h2, e1, e2, σ', l', e3, e4, ?_⟩
    rw [c.dpValK_f hfr]
    exact JobValOld.mono_stk e5 fun q h ↦ h.imp (hstk q) fun h ↦ ⟨hT2, hrdi ▸ h⟩
  · -- `drain`'s precondition at its entry
    have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by show _ ≤ c.S - fsz; omega
    obtain ⟨ev, tb, htab⟩ := h.dpTab
    have hok := c.dp_tabOk hA htab
    have hH := c.dp_head h hS hfr hO hWF hcomp htab hok hA
    refine ⟨ev, tb, htab, hok, drainInLin_of_head hI hA' hSd' (fun d' hag hk ↦ ?_)
      (c.dp_jobBytes h hS hO.slotR hok hdn hI) (h.cell_off hS (K := dpK) rfl hdn w0) (fun _ h ↦ h.elim)
      (hSR ev tb g st w0 st' htab hA hA').realized (c.dp_rtFresh h hdn), hSR ev tb g st w0 st' htab hA hA',
      fun q hq ↦ scratchRet_stk hI.fr hA'.rsp hSd' (scratch_ret hq), hA'.rdi, hA'.T2⟩
    obtain ⟨p1, p2, p3, p4⟩ := hH.pub w0 d' hag hk
    exact ⟨p1, p1.1.1, fun cl hcl _ ↦ p2 cl hcl.2.1, p3, p4⟩

/-- **The deep pass's dispatch's head on the race-free route** (`Call.dp_hinG`): `drain`'s contract from
`Call.dp_drainRF`, its precondition at its entry from `drainInH_of_head`. -/
theorem Call.dp_hinRF {k Sd Sw : Nat} (h : Pre c) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) (hcomp : c.j.Composes c.J c.H) {x : HoRFW} (hx : c.HoRFOk x)
    (hWt : ∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p)
    (hHw : HeapIgnores c.H fun p ↦ ∃ cl, x.W cl p)
    (hjob : ∀ ev tb, c.DpTab ev tb → c.DpJob ev tb Sd) (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hw : FutexWakeSpec Sw) (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) :
    KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK (c.dpPreDR Sd) (c.dpPreIS Sd) g (g 8) c.rt c.tpX (c.DpHd g)
      st.data := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  refine c.dp_hinG h hfr hO hWF hcomp hx.eff hjob hw hSd hSw (fun g st w0 _ hdn hbf ↦ ?_)
    (fun g st w0 st' hA hI hdn hA' ↦ ?_) g st hA
  · -- `drain`'s contract
    rintro m ⟨hpre, ev, tb, htab, hok, ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, -⟩, a8⟩, hstk, hrdi, hT2⟩
    rw [c.dp_jobEq w0 ev tb] at hpre
    refine (c.dp_drainRF h hfr hO hWF htab hok (hjob ev tb htab) hd hx hWt hHw hdn w0 m ⟨hpre, ⟨a1, a2, a3, a4, a5,
      a6, a7, fun q hq hb ↦ (hbf q hb).1 (hstk q hq), fun q hq hb ↦ (hbf q hb).2
        (.inl (.inl ⟨hT2, hT2, .inl (cnt_pool (p := c.pool) (by rw [← hrdi]; exact hq))⟩))⟩, a8⟩).mono
      fun _ hpo ↦ hpo.imp_left fun ⟨h1, h2, e1, e2, σ', l', e3, e4, e5⟩ ↦ ⟨h1, h2, e1, e2, σ', l', e3, e4, ?_⟩
    rw [c.dpValK_f hfr]
    exact JobValOld.mono_stk e5 fun q h ↦ h.imp (hstk q) fun h ↦ ⟨hT2, hrdi ▸ h⟩
  · -- `drain`'s precondition at its entry
    have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by show _ ≤ c.S - fsz; omega
    obtain ⟨ev, tb, htab⟩ := h.dpTab
    have hok := c.dp_tabOk hA htab
    have hH := c.dp_head h hS hfr hO hWF hcomp htab hok hA
    refine ⟨ev, tb, htab, hok, ⟨drainInH_of_head hI hA' hSd' (fun d' hag hk ↦ ?_)
      (fun p hp ↦ (c.dp_jobBytes h hS hO.slotR hok hdn hI p hp).2) (h.cell_off hS (K := dpK) rfl hdn w0)
      (fun _ h ↦ h.elim), fun p hp ↦ c.dp_rtFresh h hdn p ?_⟩,
      fun q hq ↦ scratchRet_stk hI.fr hA'.rsp hSd' (scratch_ret hq), hA'.rdi, hA'.T2⟩
    · obtain ⟨p1, p2, p3, p4⟩ := hH.pub w0 d' hag hk
      exact ⟨p1.1.1, fun cl hcl _ ↦ p2 cl hcl.2.1, p3, p4⟩
    · rcases hp with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (isNone_of_kept hA'.keep.kept h1))
      · exact .inr (.inr h1)

/-- **The deep pass's end, fusing rows** (`Call.dp_hout`'s `hEndF`): the return's facts (`Call.Ends`) and the read-only
bytes. The window's blocks are handed to the sink (`Call.sk_doneDrain`); the window holds `Call.final` and the read-only
bytes are the entry's at the head, and the dispatch keeps both (`Call.sk_keep`). -/
theorem Call.dp_endF {k : Nat} (h : Pre c) (hS : fsz + 8 ≤ c.S) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) (hcomp : c.j.Composes c.J c.H) (hst : c.j.Steps) {x : HoEffW}
    (hx : c.HoEffOk x) {g : Nat → BitVec 64} {st0 st : MachineState} {w0 : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st0)
    (hE : c.DpEnd k g w0 σc lines σ' lines' st0.data st) : c.Ends st.data ∧ c.RoAt st.data.dmem := by
  obtain ⟨⟨-, -, hrl, hdn, hJH, -, -⟩, hI, hStk, hD⟩ := hE
  obtain ⟨ev, tb, htab⟩ := h.dpTab
  have hok := c.dp_tabOk hA htab
  have hH := c.dp_head h hS hfr hO hWF hcomp htab hok hA
  have hσ : σc = (c.hoRt st0.data).1 := congrArg Prod.fst hrl
  have hl : lines = (c.hoRt st0.data).2 := congrArg Prod.snd hrl
  have hBf : c.dpBfD st0.data = c.hoBf σc lines st0.data := by
    rw [c.dpBfD_f hfr]
    unfold Call.hoBfD
    rw [← hσ, ← hl]
  rw [hBf] at hD
  obtain ⟨-, hdf, hdw, hin⟩ := h.dp_rows
  have hkl := c.kL_fuses hfr
  have hrows : 0 < c.a.windowRows := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, hrows, -⟩ := h.pre
    rcases hrows with he | ⟨he, -⟩ <;> rw [he] <;> exact Nat.two_pow_pos _
  have hpos : 0 < c.a.windowRows / 2 ^ c.kL := by
    rw [hkl]
    exact Nat.div_pos (Nat.le_of_dvd hrows hdw) (Nat.two_pow_pos _)
  -- the publication's memory
  have hpub : ∀ m : MachineData, c.PubMem dpK w0 st0.data m → c.DpKeeps w0 st0.data m.dmem := fun m hm q hq ↦ by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine hm.1 q fun hP ↦ ?_
      rcases hP with h3 | h3 | ⟨h4, h3⟩ | h3
      · exact h2 (.inl (.inr (.inl (by rw [h3]; exact ProverX64V3Clmul.DispKit.inRange_self _))))
      · exact h1 (hI.fr.frame_stk h3)
      · exact h2 (.inl (.inl ⟨h4, h3⟩))
      · exact h1 (hI.fr.out_stack h3).1
    · exact hm.2.1 q h2 h1
  obtain ⟨bs, hDn, hHp, hBl⟩ := c.sk_doneDrain (K := dpK) rfl h hS hO.fresh hx
    (SinkSeq.of_composes hcomp h.heapReads (fun _ hp ↦ h.win_off_J hp) hWF) hst (by rw [hkl]; exact hdf)
    (by rw [hkl]; exact Nat.mod_eq_zero_of_dvd hdw) hpos hH.sk hdn hJH hI hStk hD
    (fun m hm ↦ by
      obtain ⟨p1, p2, -, -⟩ := hH.pub w0 m.dmem (hpub m hm) hm.2.2
      refine ⟨p1.1, fun i hi ↦ ?_⟩
      have hi' : i < c.dpN := by rw [← c.dp_nEq hfr]; exact hi
      exact ((p2 ⟨i, i + 1, 0⟩ hi').1 i (Nat.le_refl _) (Nat.lt_succ_self i)).2.1)
    (fun m m' hv _ ↦ by
      rw [c.dpValK_f hfr] at hv
      unfold Call.SinkRun
      rw [c.dp_nEq hfr]
      exact hv)
  obtain ⟨m, m', -, -, hEf⟩ := hD.eff
  refine ⟨⟨bs, σ', lines', hDn, hHp, hBl, hH.win.congr fun q hq ↦ ?_, wordAt_one_of_get hEf.it⟩, fun q hq ↦ ?_⟩
  · exact c.sk_keep hdn hI hStk hD (h.argSafe (.inl hq)) (h.win_off_J hq) (fun hh ↦ hH.sk.heapWin q hh hq) (hWF q hq)
  · have hs := (h.argSafe_ro hq).1
    rw [c.sk_keep hdn hI hStk hD hs (hO.roJ q hq) (hH.roOff q hq)
      (hO.freshR ev tb htab q hs.mapped (.inr (.inr (.inr hq))))]
    exact hH.ro q hq

/-! ## The segment -/

/-- **`drain`'s contract for the deep job, fusing rows, on one of two routes** (named; see the module's docstring), with
`Sd` bytes of stack for the claims, `transform`'s code placed at `k`. -/
inductive Call.DpRoute (c : Call) (k Sd : Nat) : Prop where
  | lin (x : HoLinW) (hx : c.HoLinOk x) (hWt : ∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p)
      (hd : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
      (hSR : ∀ ev tb g st w0 st', c.DpTab ev tb →
        At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
        AtDrain dpK k (c.kctx w0) c.dpN Sd st.data st' →
        StepsRealizedOk c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same
          c.j.Inv ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF (c.hoRt st.data).1 (c.hoRt st.data).2 c.H
          st'.data)
  | rf (x : HoRFW) (hx : c.HoRFOk x) (hWt : ∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p)
      (hHw : HeapIgnores c.H fun p ↦ ∃ cl, x.W cl p) (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)

/-- **The deep job's code realizes its steps** (`Call.DpRoute.lin`'s `hSR`) from the trampoline's part
(`Call.DpTramp`, which holds the route's realization of the sink's steps). -/
theorem Call.dp_stepsRealized {ev tb : BitVec 64} {Sd : Nat} {x : HoLinW}
    {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData}
    (hT : c.DpTramp ev tb Sd x σc lines m) :
    StepsRealizedOk c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF σc lines c.H m :=
  let ⟨_, _, ho, hok⟩ := hT
  ⟨_, _, _, _, _, _, ho.codeSteps, fun M s hr ↦ hok M s hr.1 hr.2⟩

/-- **The deep pass's segment, fusing rows** (`c1022` to `c1158`). CONDITIONAL on `Call.DpOpen` and `Call.DpRoute`
(see the module's docstring); the other premises are the deep job's callees, its allocator and the stack budgets, as
`transform_spec_tp`'s. -/
theorem Call.seg_dpF {k Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c)
    (hfr : c.plan.fusesRows = true) {rt : Runtime} {St Ss : Nat} {cl tbk : BitVec 64} {offk : Nat}
    (hc : c.Of rt St Ss cl tbk offk) {S0 Salloc kd kr ka kf : Nat}
    (hkd : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd)
    (htls : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr")
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss)) (hw : FutexWakeSpec Sw)
    (hSd : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (hO : c.DpOpen) (hr : c.DpRoute k (Deep.deepSd S0 Ss)) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 := by
  have hrt := hc.hrt
  subst hrt
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hcomp := hc.composes.1
  have hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p := hc.composes.2
  have hjob : ∀ ev tb, c.DpTab ev tb → c.DpJob ev tb (Deep.deepSd S0 Ss) := fun ev tb htab ↦
    c.dp_jobSpecS h hfr hO hWF hcomp (c.dp_jobSpec h hc htab hkd htls hplt hset hpr hdk hcxa hpa hpf hpm hcpy hfree
      hres hrl (fun _ ↦ hO.wNz) (fun _ ↦ hO.slotJ) (fun _ p hp hq ↦ hO.slotW p hp (.inr (.inl hq)))
      (fun _ ↦ hO.tabJ ev tb htab) fun _ ↦ hO.tabs)
  rcases hr with ⟨x, hx, hWt, hd, hSR⟩ | ⟨x, hx, hWt, hHw, hd⟩
  · exact Call.seg_dpE hk
      (fun g st hA ↦ c.dp_hinLin h hfr hO hWF hcomp hx hWt hjob hd hSR hw hSd hSw g st hA)
      fun _ _ _ _ _ _ _ _ _ hA hE ↦ c.dp_endF h hS hfr hO hWF hcomp hc.steps hx.eff hA hE
  · exact Call.seg_dpE hk
      (fun g st hA ↦ c.dp_hinRF h hfr hO hWF hcomp hx hWt hHw hjob hd hw hSd hSw g st hA)
      fun _ _ _ _ _ _ _ _ _ hA hE ↦ c.dp_endF h hS hfr hO hWF hcomp hc.steps hx.eff hA hE

end

#guard_axioms Call.seg_dpF
#guard_axioms Call.dp_stepsRealized

end

end ProverX64V3Clmul.Ntt.Transform
