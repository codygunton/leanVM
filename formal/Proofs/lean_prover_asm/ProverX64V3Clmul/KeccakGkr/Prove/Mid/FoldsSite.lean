module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsNew
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.JobBytes
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.OpenJoin
public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Dispatch

/-!
# `Witness::prove`'s `BitFold` dispatch: the site (x86-64)

- `foldsHeadK`: the head (`c746`) as the kit's; `folds_byte`: each byte of the job there is a `JobByte`; `folds_jobIn`: the job as its claims take it;
- `FoldsEnd`: the dispatch's end (directive `883`), by either path;
- `folds_pool`: the pool's path, from `POOL`'s test: a claim stops at a refused allocation, or the end.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.KeccakGkr.OpenFolds (JobIn JobPlace)
open ProverX64V3Clmul.KeccakGkr.OpenFolds2 (foldCalls)
open ProverX64V3Clmul.BitFold (newStack)

@[expose] public section

/-- The job's bytes: what the claims read, and the output's buffer. -/
def FoldsJb [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (q : BitVec 64) : Prop := FoldsRd c g q ∨ InRange (g 108) (56 * nG c) q

/-- **The dispatch's end** (directive `883`), from the head `st0` (runtime `σc`, lines `lines`), with the runtime `σ'` and the lines `lines'` that the
dispatch left and the `BitFold`s' blocks `tn`: the registers that the code after it reads; `IN_TASK`'s address in its slot; what may have changed since
the head; the `BitFold`s; `prove`'s run, with their blocks. -/
structure FoldsEnd [Host] (k : Nat) (c : Call) (g : Nat → BitVec 64) (st0 : MachineState) (lines : Nat → BitVec 64 × Nat) (σc : RtState)
    (lines' : Nat → BitVec 64 × Nat) (σ' : RtState) (tn : Nat → BitVec 64 × BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 883)
  rsp : rspOf st.data = c.base + 16#64
  regs : ∀ r ∈ kitK1.outRegs, reg st.data r.1 = r.2.eval c st0.data
  kept : KeptOff (RtMem σc c.X.T lines st0.data.dmem) st0.data.dmem st.data.dmem
  same : SameOutside st0.data.dmem st.data.dmem fun q ↦ DispW kitK1 c st0.data q ∨ InRange (g 108) (56 * nG c) q ∨
    (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines st0.data.dmem q
  slot : WordAt st.data.dmem (c.base + BitVec.ofNat 64 48) 8 c.X.it.toNat
  new : FoldsNew c g σc lines st0.data σ' lines' tn st.data.dmem
  away : Away k c c746 (P746 c) g st0 (fun q ↦ False ∨ InRange c.base 2008 q) lines' (foldsNb c tn ++ blk731 c g) σ' st.data

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {sps : List (BitVec 64)} {lines : Nat → BitVec 64 × Nat} {σc : RtState}

/-- The vtable of the site's job. -/
theorem foldsVt_kit (he : Entry c) : ProveVt c.Rd c.m0.dmem kitK1.vt kitK1.tramp := he.vt

omit [Host] in
theorem slotsIn1 : SlotsIn kitK1 := fun s hs ↦ by
  have e : s = (48, 8, .it) ∨ s = (64, 8, .lock) ∨ s = (72, 4, .zero) := by simpa [kitK1] using hs
  rcases e with rfl | rfl | rfl <;> decide

/-- The groups fit in memory. -/
theorem nG_le {d : MachineData} (hP : P746 c g d) : 24 * nG c ≤ 2 ^ 64 := by
  have := hP.p.p.p.groups.1
  unfold nG
  omega

omit [Host] in
/-- The output's buffer is a block of the run. -/
theorem buf_blk [Kraken.Labels] {d : MachineData} (hP : P746 c g d) {q : BitVec 64} (hq : InRange (g 108) (56 * nG c) q) :
    ∃ b ∈ bufBl g, InRange b.1 b.2 q := by
  refine mem_capBl ?_ hq
  have hn := hP.p.p.p.groups.1
  rw [hP.p.p.cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nG; omega)]

/-- **The head** (`c746`) as the kit's, with the groups' count. -/
theorem foldsHeadK {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st0 (rtRel (RelC c)))
    {bl : List Region} (hr : RunAt c lines bl (sp1 c) σc st0.data) :
    AtHead kitK1 k c c746 (P746 c) g st0 (fun _ ↦ False) lines bl σc (nG c) st0 := by
  have hb0 : (c746.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hP := hA.p
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval (c746.envAt k g st0.data) = c.base + BitVec.ofNat 64 o := fun o ↦ by
    show (c746.envAt k g st0.data).base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hb0, BitVec.ofInt_natCast]
  have hsp : rspOf st0.data = c.base + 16#64 := (hA.m.regs .rsp (.ptr 0 16) rfl).trans (hptr 16)
  have hax : reg st0.data .rax = g 113 := hA.m.regs .rax (.var 113) rfl
  have h14 : reg st0.data .r14 = g 102 := hA.m.regs .r14 (.var 102) rfl
  have h15 : reg st0.data .r15 = c.base + BitVec.ofNat 64 104 := (hA.m.regs .r15 (.ptr 0 104) rfl).trans (hptr 104)
  have hbp : reg st0.data .rbp = g 105 := hA.m.regs .rbp (.var 105) rfl
  have h16 := At2.wordAt0 hA hb0 (o := 16) (v := .var 105) (by decide)
  have hle := nG_le hP
  refine ⟨hA.pc, hsp, ?_, h14.trans hP.p.p.p.groupsLen.1, by omega, Away.of_at2 hA hr hP.p.p.p.k.df, fun r hr' ↦ ?_, .inl (by simp [kitK1])⟩
  · show BinOp.apply .add .W64 (reg st0.data .rax) (addrOf inTaskDtpoffLabel) = c.X.it
    rw [hax, hP.p.tb]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · have e : r = (.r15, .lea 104) ∨ r = (.rbp, .word 16) := by simpa [kitK1] using hr'
    rcases e with rfl | rfl
    · exact h15
    · show reg st0.data .rbp = BitVec.ofNat 64 (wordOf st0.data.dmem (c.base + BitVec.ofNat 64 16) 8)
      rw [h16.2, hbp]
      exact (toNat_ofNat_eq (g 105)).symm

/-- **Every byte of the job** at the head. -/
theorem folds_byte (he : Entry c) {d : MachineData} (hP : P746 c g d) (hr : RunAt c lines (blk731 c g) (sp1 c) σc d) {q : BitVec 64} (hq : FoldsJb c g q) :
    JobByte kitK1 c lines σc d q := by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  rcases hq with (⟨h1, h2⟩ | ⟨b, hb, hin⟩ | hq) | hq
  · refine jobByte_frame he hr h1 h2 fun s hs ↦ ?_
    have hs16 : s.1 + s.2.1 ≤ 104 := by
      have e : s = (48, 8, .it) ∨ s = (64, 8, .lock) ∨ s = (72, 4, .zero) := by simpa [kitK1] using hs
      rcases e with rfl | rfl | rfl <;> decide
    have e1 : (c.base + BitVec.ofNat 64 s.1).toNat = c.base.toNat + s.1 := toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1]
    omega
  · exact jobByte_block he slotsIn1 hr (List.mem_append_left _ hb) hin
  · exact jobByte_rd he slotsIn1 hr hq
  · obtain ⟨b, hb, hin⟩ := buf_blk hP hq
    exact jobByte_block he slotsIn1 hr (List.mem_append_right _ hb) hin

/-- What the claims read is none of the output. -/
theorem folds_sep (he : Entry c) {d : MachineData} (hP : P746 c g d) (hr : RunAt c lines (blk731 c g) (sp1 c) σc d) {q : BitVec 64} (hq : FoldsRd c g q) :
    ¬ InRange (g 108) (56 * nG c) q := fun hin ↦ by
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  obtain ⟨b, hb, hin⟩ := buf_blk hP hin
  have hb' : b ∈ blk731 c g := List.mem_append_right _ hb
  rcases hq with ⟨h1, h2⟩ | ⟨b', hb1, hin'⟩ | hq
  · exact he.block_not_stack hr hb' hin (frame_scratch he (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega))
  · have hap := (List.pairwise_append.mp hP.p.p.run.2.2).2.2 b' hb1 b hb
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hr.blockNw (List.mem_append_left _ hb1)) (hr.blockNw hb') hin hin'
  · exact (hr.rdByte he hq (he.rdMap _ hq)).2 b hb' hin

omit [Host] in
/-- A group's place in the output. -/
theorem outA_buf [Kraken.Labels] {t : Nat} (ht : t < nG c) {q : BitVec 64} (hq : InRange ((layF c g sps).outA t) 56 q) : InRange (g 108) (56 * nG c) q := by
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange hq
  rw [show (layF c g sps).outA t = g 108 + BitVec.ofNat 64 (56 * t) from rfl, add_add_ofNat] at e
  rw [e]
  exact inRange_of_lt _ (by omega)

/-- **The job as its claims take it**, in a memory `d` that agrees with the head's on the bytes that they read. -/
theorem folds_jobIn (he : Entry c) {kT : Nat} (hpT : Placed OpenStepSumsClosure02.code kT) {d0 : MachineData} (hP : P746 c g d0)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc d0) (hlay : (layF c g sps).In (FoldsRd c g) d0.dmem) {S : Nat} (hS : 216 + newStack c.rt.budget ≤ S)
    {d : DataMem} (hd : ∀ q, FoldsRd c g q → d.get? q = d0.dmem.get? q) :
    JobIn kT (layF c g sps) c.rt S c.rt.budget (FoldsRd c g) (kitK1.kit.job c (nG c)) (FoldsJb c g) d where
  data := rfl
  entry := hpT.label rfl
  tasks := rfl
  room := hS
  budget := Nat.le_refl _
  lay := hlay.agree (fun _ h ↦ h) hd
  outNw := hP.p.p.nw
  read := fun q hq ↦ ⟨.inl hq, fun t ht h ↦ folds_sep he hP hr hq (outA_buf ht h)⟩
  out := fun t ht q h ↦ ⟨.inr (outA_buf ht h), fun ⟨l, hl, _, hin⟩ ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    refine (folds_byte he hP hr (.inr (outA_buf ht h))).got l hl j hj ?_
    rw [← e]
    exact ProverX64V3Clmul.Mle.FillTab.inRange_self _⟩

/-- A claim's refused allocation ends in the allocator's failure. -/
theorem foldCalls_exits {kT kn : Nat} : AllocExits (foldCalls kT kn) := fun s hs st h ↦ by
  unfold foldCalls at hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact .inr h
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr h
    · exact BitFold.nullCalls_exits s hs st h

omit [Host] in
/-- A new block's bytes are none that the dispatches keep fixed: they were the runtime's, unmapped or in an old line at the head. -/
theorem newBlocks_fixed [Kraken.Labels] {d0 : MachineData} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {nb : List Region}
    (hdisp : DispAt c.X σc lines d0.dmem) (hN : NewBlocks c σc lines d0 σ' lines' nb) : ∀ b ∈ nb, ∀ q, InRange b.1 b.2 q → ¬ c.X.Fixed d0.dmem q := fun b hb q hq hf ↦ by
  have hS := Disp.shared_iff.mpr (.inl hf : _ ∨ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q)
  rcases ((hN b hb).2 q hq).1 with h | h | ⟨i, hi, h⟩
  · exact (hdisp.own q hS).1 h
  · exact not_isNone_of_isSome (hdisp.mapped q hS) h
  · exact hdisp.linesApart i hi q h hf

/-- **The `BitFold`s' dispatch on the pool's path**: from `POOL`'s test, a claim stops at a refused allocation, or the dispatch's end. -/
theorem folds_pool (hp : Placed WitnessProve.code k) (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st0 (rtRel (RelC c))) (hlay : (layF c g sps).In (FoldsRd c g) st0.data.dmem)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st0.data) (hT : 2 ≤ c.X.T) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hS : 216 + newStack c.rt.budget ≤ Sd) {kT kn : Nat} (hpT : Placed OpenStepSumsClosure02.code kT) (hpn : Placed Field.BitFoldNew.code kn)
    (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d) (hd : DrainSpecMachine c.rt Sd c.X.cell c.X.off) {st1 : MachineState}
    (h : ProverX64V3Clmul.DispKit.AtPool kitH1 k c (nG c) st0.data st1) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (foldCalls kT kn) st ∨ ∃ lines' σ' tn, FoldsEnd k c g st0 lines σc lines' σ' tn st) st1 := by
  have hP := hA.p
  have hh := foldsHeadK hA hr
  have hk := hh.kit he (foldsVt_kit he)
  have HP := openPre_of (K := kitK1) he hr hT (foldsVt_kit he) hh.rsp
  have hdisp := hr.disp
  have PP := hdisp.pool hT
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hle := nG_le hP
  have hbud : c.rt.budget ≤ Sd + drainFrame := by unfold newStack at hS; omega
  refine Eventually.bind (ProverX64V3Clmul.DispKit.SiteCert.open_stepK (H := kitH1) hp hk open1 open1_ok kitD1.okN kitD1.okSl h)
    fun o ⟨hcore, hshut, h14⟩ ↦ ?_
  have OF := ProverX64V3Clmul.DispKit.SiteCert.facts hk.inv HP hh.rsp hT siteC1_ok kitD1.okSl kitD1.okData hSd hcore
  have hroom : CounterRoom c.X.T (nG c) 0 := by
    have hnw := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
    unfold NoWrap workerBytes at hnw
    exact ⟨Nat.zero_le _, by omega⟩
  have hex : AllocExits (foldCalls kT kn) := foldCalls_exits
  have DA := ProverX64V3Clmul.DispKit.SiteCert.dispatchAt (claimNull_ok hex) hk.inv hT siteC1_ok hp hSd hbud hcore hshut hroom hdisp.w0E hdisp.cellE
    hdisp.cellsGot OF
  have hVR := ProverX64V3Clmul.DispKit.SiteCert.view_regs (k := k) (c := c) (Sd := Sd) (o := o) siteC1_ok σc.thr
  generalize siteC1.view WitnessProve.code k c Sd σc.thr o.data = m at OF DA hVR
  have hbyte := fun {q} (hq : FoldsJb c g q) ↦ folds_byte he hP hr hq
  have hjm : ∀ {q}, FoldsJb c g q → m.dmem.get? q = st0.data.dmem.get? q := fun hq ↦
    pub_job hk.inv OF.memV.keep (l := "malloc") (by simp [runtimeSyms]) (.inl (hbyte hq))
  have hJ := folds_jobIn he hpT hP hr hlay hS (d := m.dmem) fun q hq ↦ hjm (.inl hq)
  refine Eventually.bind (OpenFolds2.folds_dispatch hd DA hpT hpn (fun _ h ↦ h) hJ (fun stk mem ↦ ⟨fun q hq ↦ OF.memV.keep.kept q (hbyte hq).map,
    fun q hq ↦ (hbyte hq).off he hr hT hSd HP OF (siteC1.wait c.X.p m).Slot stk mem, fun t ht q hq ↦ ?_⟩) (hho σc _ OF.rtV)) fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inl h)) ?_
  · obtain ⟨b, hb, hin⟩ := buf_blk hP (outA_buf ht hq)
    exact JobByte.fixed he slotsIn1 hr hT (foldsVt_kit he) OF (List.mem_append_right _ hb) hin (fun _ ↦ ProverX64V3Clmul.DispKit.SiteCert.noSlot) stk mem
  rintro ⟨p1, p2, p3, ⟨γ, p4⟩, -⟩
  obtain ⟨r1, r2, r3⟩ := ProverX64V3Clmul.DispKit.SiteCert.out siteC1_ok hp p2 p1
  obtain ⟨-, -, -, -, -, hL⟩ := p4.out
  have hwp : WordAt m.dmem (c.X.p + BitVec.ofNat 64 poolWorkers) 8 c.X.wp.toNat := by
    refine (ProverX64V3Clmul.Runtime.PoolAt.workers PP.pool).1.of_agree fun i hi ↦ ?_
    have hw : poolWorkers = 576 := rfl
    have hpb : poolBytes = 640 := rfl
    rw [add_add_ofNat]
    exact OF.memV.pool _ (by omega) (by unfold ProverX64V3Clmul.Runtime.PubOff; omega)
  obtain ⟨cs, gs, lines', ht, hQ, hdis, hWM, hwk⟩ := hL.waitMem (Bf := InRange (g 108) (56 * nG c)) hwp OF.rdi
    fun cl q hc ⟨t, h1, h2, h3⟩ ↦ outA_buf (Nat.lt_of_lt_of_le h2 hc.2.1) h3
  rw [OF.rdi] at p3
  have hBf : ∀ q, InRange (g 108) (56 * nG c) q → ∃ b ∈ blk731 c g, InRange b.1 b.2 q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := buf_blk hP hq
    exact ⟨b, List.mem_append_right _ hb, hin⟩
  have h14' : reg st2.data .r14 = reg st0.data .r14 := by
    refine (r2 .r14 (by simp [siteC1])).trans ((hVR.2.2.2 .r14 (by simp [siteC1])).trans ((h14 .r14 List.mem_cons_self).trans ?_))
    exact h.regs (.r14, .reg .r14) (by simp [kitRs1])
  refine (ProverX64V3Clmul.DispKit.after_waitMem hp hk HP hT kitD1.okSl (kr := [.r14]) (lockO := 64) kitD1.okIt rfl rfl (fun _ ↦ by decide) kitD1.wU kitD1.okU hSd
    (bf_kit he hh hBf) OF hWM p3 hwk p1 (by rw [show reg st2.data .rsp = _ from r1, hVR.2.1, BitVec.sub_add_cancel])
    ((r2 .r15 (by simp [siteC1])).trans hVR.2.2.1) r3 (fun x v hx ↦ ?_)).mono fun st' E ↦ .inr ?_
  · simp only [ProverX64V3Clmul.DispKit.knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr', rfl, rfl⟩, -⟩ := hx
    have e : r = (.r14, .kept .r14) := by simpa [kitK1, DispSite.kit] using hr'
    subst e
    exact h14'
  have hrt2 : ∀ {q}, ¬ RtMem σc c.X.T lines st0.data.dmem q → (st0.data.dmem.get? q).isSome → ¬ RtMem σc c.X.T lines m.dmem q := by
    rintro q h1 h2 (h | h | h)
    · exact h1 (.inl h)
    · exact not_isNone_of_isSome (OF.memV.keep.kept q h2) h
    · exact h1 (.inr (.inr h))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := id hWM.step
  obtain ⟨tn, hN⟩ := foldsNew_of (sps := sps) (d0 := st0.data) ht hQ hdis s1.2.1 (fun w hw h0 ↦ (s2 w hw).2.1 h0) fun b hb hn p hp ↦ by
    rcases s6 b hb hn p hp with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      cases hx : st0.data.dmem.get? p with
      | none => rfl
      | some v => exact absurd h (not_isNone_of_isSome (OF.memV.keep.kept p (by rw [hx]; rfl)))
    · exact .inr (.inr h)
  -- The locks' release leaves the output and the blocks alone.
  have hjoin : ∀ {q}, ¬ c.X.Fixed st0.data.dmem q → st'.data.dmem.get? q = st2.data.dmem.get? q := fun {q} hF ↦
    E.join q (fun h ↦ hF (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))) fun h ↦ hF (.inl ⟨hT, hT, .inl h⟩)
  have hFS : ∀ {q}, ¬ c.X.Shared lines st0.data.dmem q → ¬ c.X.Fixed st0.data.dmem q := fun h hf ↦ h (Disp.shared_iff.mpr (.inl hf))
  have hnbF := newBlocks_fixed hdisp hN.new
  have A := Away.openedN (K := kitK1) he hh.away hT (foldsVt_kit he) hh.rsp kitD1.okSl hP.p.p.run.2.1 hBf s4 E (newLive_kept OF.memV.keep.kept s6) hN.new
  refine ⟨lines', γ.rt, tn, E.pc, E.rsp, E.regs, E.kept, fun q hq ↦ E.same q fun hx ↦ hq ?_, ?_, ⟨fun t ht ↦ ?_, hN.new, hN.pos, hN.apart⟩, A⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl ⟨hT, hx⟩))
    · exact .inr (.inr (.inr hx))
  · have h48 : WordAt m.dmem (c.base + BitVec.ofNat 64 48) 8 c.X.it.toNat := OF.memV.keep.slots (48, 8, .it) (by simp [kitK1])
    refine h48.of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    have hst := he.frame_stack (i := 48 + i) (by omega)
    have hv : (c.base + BitVec.ofNat 64 (48 + i)).toNat = c.base.toNat + (48 + i) := toNat_add_ofNat _ _ (by omega)
    have hS := hr.stackX _ (.inl hst)
    have ho : ¬ σc.own _ := KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst
    have hm := hr.stackMapped he hst
    have hoff := off_disp (K := { kitK1 with slots := [], hslots := [] }) hr hS ho hm (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
      (fun s hs ↦ absurd hs List.not_mem_nil) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
    refine (hjoin (hFS hS)).trans (hWM.keep _ (fun h ↦ ?_) (fun {o} h1 _ h ↦ hS (.inl (.inl ⟨hT, .inl ⟨hT, .inl (ProverX64V3Clmul.DispKit.pool_word h1 h)⟩⟩)))
      (hrt2 (fun h ↦ hoff (.inr (.inr h))) hm) (fun h ↦ hoff (.inr (.inl ⟨hT, h⟩))) fun h ↦ ?_)
    · have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
      have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.base.toNat + 8 - (Sd + drainFrame) := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
      unfold scratch at h
      rw [OF.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, hv] at h
      omega
    · obtain ⟨b, hb, hin⟩ := hBf _ h
      exact he.block_not_stack hr hb hin hst
  · have hb := fun b (hb : b ∈ foldBl (rowM c ((groupsM c).getD t (0, []))) (tn t)) i (hi : i < b.2) ↦
      hjoin (hnbF b (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hb⟩) _ (inRange_of_lt _ hi))
    refine OpenFolds.foldAt_move (hN.fold t ht) (fun i hi ↦ ?_) (hb _ List.mem_cons_self) (hb _ (List.mem_cons_of_mem _ List.mem_cons_self))
    suffices hq : InRange (g 108) (56 * nG c) _ from E.join _
      (fun h ↦ (hbyte (.inr hq)).shared (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))
      fun h ↦ (hbyte (.inr hq)).shared (.inl (.inl ⟨hT, .inl ⟨hT, .inl h⟩⟩))
    rw [add_add_ofNat]
    exact inRange_of_lt _ (by omega)

end

#guard_axioms folds_pool

end ProverX64V3Clmul.KeccakGkr.Prove
