module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg1153
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose

/-!
# `Witness::prove` from the `BitFold`s built to the `AtInstance` stored (x86-64)

- `sums_inl`: the sums' dispatch where the site calls the trampoline itself (one task or one thread);
- `sums_1018_1153`: the dispatch from its head, by either path;
- `SumsH`: what the stretch needs of the host and of its callees; `sums_883_1239`: the stretch `Sums1239Stmt`.

`Runtime/Witness/Joint/KeccakStretch.lean` shows `SumsH` for a call with two threads. **The conditions are not shown together**: it does not show `Entry` of that call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout JobEnv Inv Reads RdG Bytes)

@[expose] public section

/-- **At the trampoline's entry**, called by the site: what the job's own run asks (`StepSums.inlineRunTo`), with `Si` bytes of stack, the runtime at
`σc` with the workers' scratches `lines`, and that the job's bytes and the stack are none of the runtime's. -/
structure InlPre [Host] (c : Call) (y : Layout) (Si : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  inv : Inv y m.dmem
  zero : ∀ q, InRange y.buf (24 * y.N) q → m.dmem.get? q = some 0
  stack : ∀ q, scratchRet m Si q → ¬ Bytes y q
  rule : DataRule c.rt (fun q ↦ regionsW y.reg y.tasks ⟨0, y.tasks, 0⟩ q ∨ scratchRet m Si q) m
  got : GotSeen m Si
  rt : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines m.dmem
  off : ∀ q, (InRange y.buf (24 * y.N) q ∨ scratch m Si q) → ¬ σc.own q ∧ GotApart q 1 ∧
    ∀ i < c.X.T, ¬ InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q

/-- The sums in the buffer, in the shape of a dispatch's `Val`. -/
def SumsVal (y : Layout) (_ : RtState) (_ : Nat → BitVec 64 × Nat) (_ : RtState) (_ : Nat → BitVec 64 × Nat) (_ m' : MachineData) : Prop :=
  y.sums.size = y.N ∧ ∀ e < y.N, F192At (fun _ ↦ True) m'.dmem (y.elA e) (y.sums.getD e 0)

/-- **What the stretch `883 → 1239` needs**: the trampoline and `fold_group` in the host; the pool's dispatches with room for a claim; the
libc's functions, `memset` also in the trampoline's stack. -/
def SumsH [Host] (c : Call) : Prop :=
  (∃ kT, Placed OpenStepSumsClosure04.code kT) ∧ StepSums.FoldsPlaced ∧
    (∃ Sd, ClaimDrains c.rt Sd c.X.cell c.X.off ∧ StepSums.stackRoom StepSums.L2 c.rt.budget Sd ∧ Sd + drainFrame + 8 ≤ c.S) ∧
    (∃ Sm Si, MemsetSpec c.rt Sm ∧ StepSums.stackRoom StepSums.L2 Sm Si ∧ Si + 8 ≤ c.S) ∧
    MallocSpec c.rt c.S ∧ MemsetSpec c.rt c.S ∧ FreeSpec c.rt c.S ∧ MemcpySpec c.rt c.S

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {tns : List (BitVec 64 × BitVec 64)} {sps : List (BitVec 64)}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}

omit [Host] in
/-- The eight bytes before a buffer of `24`-byte elements are none of its own. -/
theorem before_buf {b : BitVec 64} {n : Nat} (h : NoWrap b (24 * n)) {i : Nat} (hi : i < 8) : ¬ InRange b (24 * n) (b - 8#64 + BitVec.ofNat 64 i) := fun hin ↦ by
  have e : b - 8#64 + BitVec.ofNat 64 i - b = BitVec.ofNat 64 (2 ^ 64 - 8 + i) := by
    rw [show BitVec.ofNat 64 (2 ^ 64 - 8 + i) = BitVec.ofNat 64 (2 ^ 64 - 8) + BitVec.ofNat 64 i from BitVec.ofNat_add _ _]
    bv_omega
  unfold NoWrap at h
  unfold InRange at hin
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hin
  omega

/-- **The trampoline's call in the shape of a dispatch's**: the runtime as it was, the buffer the sums. -/
theorem sums_tramp {kT : Nat} (hpT : Placed OpenStepSumsClosure04.code kT) (hFP : StepSums.FoldsPlaced) {Sm Si : Nat}
    (hms : MemsetSpec c.rt Sm) (hS : StepSums.stackRoom StepSums.L2 Sm Si) {n : Nat} (hn : n = (layM c g tns sps).tasks) (e : BitVec 64)
    (he' : e = (layM c g tns sps).e) (T : Nat) (cell : BitVec 64) (w0 : Nat) :
    ProverX64V3Clmul.DispKit.CallOrStop (fun _ ↦ False) (Kraken.label! sumsTramp)
      (fun m ↦ reg m .rdi = e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧ 0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧
        m.df = false ∧ WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ InlPre c (layM c g tns sps) Si σc lines m)
      (ProverX64V3Clmul.DispKit.DispPost Si (fun _ ↦ False) (InRange (g 82) (48 * nM c)) c.rt σc c.X.T c.X.tbs c.X.off lines (SumsVal (layM c g tns sps))) := by
  rintro m ⟨p1, p2, p3, -, p5, -, -, -, -, P⟩
  let y := layM c g tns sps
  refine (StepSums.inlineRunTo StepSums.K2.tramp hpT (.inr rfl) hFP hms hS y rfl rfl (fun _ ↦ False) m
    ⟨p1.trans he', p2, by rw [p3, hn], p5, P.stack, P.inv, P.rule, P.got⟩).mono fun st h ↦ h.imp_left fun ⟨h1, h2, hso, hsv, hdf⟩ ↦ ⟨h1, h2, ?_⟩
  -- The trampoline writes the buffer and its stack.
  have hW : SameOutside m.dmem st.data.dmem fun q ↦ InRange y.buf (24 * y.N) q ∨ scratch m Si q := fun q hq ↦ by
    refine (hso q fun h ↦ hq (.inr h)).trans ?_
    rw [← regionsEff_whole y.task y.tasks 0 m.dmem]
    exact sums_eff P.inv (cell := y.buf - 8#64) (fun i hi ↦ before_buf P.inv.bufN hi) _ m.dmem q fun h ↦ hq (.inl h)
  have hrt : RtAt c.rt σc st.data.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same P.rt hsv.2 hW (fun q hq ↦ (P.off q hq).1)
    fun l hl i hi hq ↦ (P.off _ hq).2.1 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have htls := ProverX64V3Clmul.DispKit.tls_of_same P.tls hsv.2 hW fun i hi q hq h ↦ (P.off q h).2.2 i hi hq
  refine ⟨⟨hsv.1, fun q _ hq ↦ hsv.2 q hq⟩, hdf, σc, lines, ⟨hrt, htls, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun b hb _ ↦ hb, fun q hq ↦ .inl hq,
    fun b hb hn ↦ absurd hb hn, rfl, rfl⟩, fun q hq ↦ hW q fun h ↦ hq ?_, ?_⟩
  · exact h.elim (fun h ↦ .inr (.inr (.inl (layM_buf.mp h)))) .inl
  · refine y.sums_at (y.el_taskRegions (cell := y.buf - 8#64) P.inv.bufN fun i hi ↦ before_buf P.inv.bufN hi) rfl P.inv.env.nLog9 P.inv.env.n_pos P.zero fun q hq ↦
      hso q fun h ↦ P.stack q (by unfold scratch at h; unfold scratchRet; unfold InRange at h ⊢; omega) (.inr hq)

/-- **At the trampoline's entry from the inline path.** -/
theorem sums_inlPre (he : Entry c) {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c)))
    (H : SumsHead c g tns sps st0.data) (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) {Si : Nat} (hSi : Si + 8 ≤ c.S)
    {st : MachineState} (h : ProverX64V3Clmul.DispKit.AtTramp kitK2.kit k c (nM c / 512) st0.data st) :
    InlPre c (layM c g tns sps) Si σc lines st.data := by
  have hh := sumsHeadK hA hr
  have hk := hh.kit he (sumsVt_kit he)
  have hI := hk.inv
  have hf := hI.fr
  have hdisp := hr.disp
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hrsp : rspOf st.data = c.base + 8#64 := h.rsp
  have hinv0 := H.inv he hr
  have hbyte := fun {q} (hq : Bytes (layM c g tns sps) q) ↦ H.byte he hr hq
  have hjm : ∀ {q}, (JobByte kitK2 c lines σc st0.data q ∨ InRange (gotAddr "memset") 8 q) → st.data.dmem.get? q = st0.data.dmem.get? q := fun hq ↦
    pub_job hI h.keep (by simp [runtimeSyms]) hq
  have hstk : ∀ {q}, scratchRet st.data Si q → kitK2.kit.Stk c q := fun {q} hq ↦ ProverX64V3Clmul.DispKit.scratchRet_stk hf h.rsp hSi hq
  have h8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hlow : ∀ {q}, scratchRet st.data Si q → q.toNat < c.base.toNat + 16 := fun {q} hq ↦ by
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 Si).toNat = c.base.toNat + 8 - Si := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hq
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  have hstack : ∀ q, scratchRet st.data Si q → ¬ Bytes (layM c g tns sps) q := fun q hq hb ↦ by
    have h1 := (hbyte hb).stack ((stk_iff he).mp (hstk hq))
    have := hlow hq
    omega
  have hrt : RtAt c.rt σc st.data.dmem := h.keep.rtAt hI
  have hsg : ∀ {q}, kitK2.kit.Stk c q → GotApart q 1 := fun {q} hq l hl i hi hin ↦
    hI.stkGot l hl i hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin ▸ hq)
  have hsR : ∀ {q}, scratch st.data Si q → scratchRet st.data Si q := fun {q} hq ↦ by
    unfold scratch at hq; unfold scratchRet; unfold InRange at hq ⊢; omega
  have hcellS : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q → c.X.Shared lines st0.data.dmem q := fun i hi q hq ↦
    .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
  refine ⟨hinv0.congr (fun q hq ↦ hjm (hq.imp_left fun h ↦ hbyte (.inl h))) fun q hq ↦ h.keep.kept q (hbyte hq).map, fun q hq ↦ ?_, hstack, ?_, ?_, hrt,
    ProverX64V3Clmul.DispKit.tls_of_same hI.tls h.keep.kept h.keep.same fun i hi q hq hx ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hjm (.inl (hbyte (.inr hq)))]
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange (layM_buf.mp hq)
    exact H.zero j hj
  · refine .of_inv (.of (by rw [hrsp, h8]; have := hf.al; have : c.base.toNat % 16 = 0 := this; omega) h.df) hrt.1 fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact (hbyte (.inr ((layM c g tns sps).regionsW_buf hq))).own
    · exact hI.stkOwn q (hstk hq)
  · exact ⟨fun l hl ↦ ⟨(hrt.2.2.1 l hl).1, (hrt.2.2.1 l hl).2.1⟩, fun q hq ↦ hsg (hstk hq)⟩
  · have hs := hcellS i hi q hq
    rcases hx with hx | hx | hx | hx
    · exact (hdisp.apart q (.inr (.inl (by rw [hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
    · exact hr.stackX q (.inl (frame_scratch he hx)) hs
    · exact (hdisp.apart q (.inl ⟨hx.1, .inl hx.2⟩)).2.2.2.1 i hi hq
    · exact hr.stackX q (.inl (he.out_stack hx).1) hs
  · rcases hq with hq | hq
    · have hb := hbyte (.inr hq)
      exact ⟨hb.own, hb.got, fun i hi h ↦ hb.shared (.inr (.inr (.inl ⟨i, hi, h⟩)))⟩
    · have hs := hstk (hsR hq)
      exact ⟨hI.stkOwn q hs, hsg hs, fun i hi h ↦ hr.stackX q (.inl ((stk_iff he).mp hs)) (hcellS i hi q h)⟩

/-- **The sums' dispatch where the site calls the trampoline itself.** -/
theorem sums_inl (hp : Placed WitnessProve.code k) (he : Entry c) {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c))) (H : SumsHead c g tns sps st0.data)
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) {kT : Nat} (hpT : Placed OpenStepSumsClosure04.code kT)
    (hFP : StepSums.FoldsPlaced) {Sm Si : Nat} (hms : MemsetSpec c.rt Sm) (hS : StepSums.stackRoom StepSums.L2 Sm Si) (hSi : Si + 8 ≤ c.S)
    {st1 : MachineState} (h : ProverX64V3Clmul.DispKit.AtInl kitK2.kit k c kitRs2 st0.data st1) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ lines' σ', SumsEnd k c g tns sps st0 lines σc lines' σ' st) st1 := by
  have hh := sumsHeadK hA hr
  have hk := hh.kit he (sumsVt_kit he)
  have hBf : ∀ q, InRange (g 82) (48 * nM c) q → ∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 q := fun q hq ↦ ⟨sumsBl c g, List.mem_cons_self, hq⟩
  have htk : (layM c g tns sps).tasks = nM c / 512 := (layM c g tns sps).tasks_eq he.shape.nLog_ge (Nat.two_pow_pos _)
  have hn0 : nM c / 512 ≠ 0 := by have := nM_ge he; omega
  refine (ProverX64V3Clmul.DispKit.inl_done (Stp := fun _ ↦ False) kitD2 kitI2 hp hk (bf_kit he hh hBf) hSi
    (Val := SumsVal (layM c g tns sps)) (PreI := fun σ ls m ↦ InlPre c (layM c g tns sps) Si σ ls m)
    (sums_tramp hpT hFP hms hS htk.symm _ rfl _ _ _) (fun st' h' ↦ sums_inlPre he hA H hr hSi h') (fun h0 ↦ absurd h0 hn0) h).mono
    fun st' h' ↦ h'.elim False.elim fun ⟨σ', lines', h'⟩ ↦ ⟨lines', σ', ?_⟩
  have E := atDone_of he hh kitD2.okSl H.run.2.1 hBf h'
  have h105 : reg st'.data .rbp = g 105 := by
    have h1 := E.regs (.rbp, .word 16) (by exact List.mem_singleton_self _)
    have hb0 : (c1018.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
    have h16 := At2.wordAt0 hA hb0 (o := 16) (v := .var 105) (by decide)
    refine h1.trans ?_
    show BitVec.ofNat 64 (wordOf st0.data.dmem (c.base + BitVec.ofNat 64 16) 8) = _
    rw [h16.2]
    exact toNat_ofNat_eq (g 105)
  obtain ⟨m, m', ⟨v1, v2⟩, hm⟩ := E.val
  refine ⟨E.pc, E.rsp, h105, E.same.1, fun q hq ↦ E.same.2 q fun hx ↦ hq ?_, E.away [] fun b hb ↦ absurd hb List.not_mem_nil, v1, fun e hee ↦ ?_⟩
  · rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr hx))
  · refine f192At_agree (v2 e hee) fun j hj ↦ hm _ fun hd ↦ ?_
    have hin : InRange (layM c g tns sps).buf (24 * (layM c g tns sps).N) ((layM c g tns sps).elA e + BitVec.ofNat 64 j) := by
      rw [show (layM c g tns sps).elA e = (layM c g tns sps).buf + BitVec.ofNat 64 (24 * e) from rfl, add_add_ofNat]
      have : e < (layM c g tns sps).N := hee
      exact inRange_of_lt _ (by omega)
    exact (H.byte he hr (.inr hin)).disp (.inl hd)

/-- **The sums' dispatch** (`c1018` to `c1153`), by either path. -/
theorem sums_1018_1153 (hp : Placed WitnessProve.code k) (he : Entry c) (hH : SumsH c) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨⟨kT, hpT⟩, hFP, ⟨Sd, hd, hS, hSd⟩, ⟨Sm, Si, hms, hSm, hSi⟩, -⟩ := hH
  obtain ⟨tns, sps, H⟩ := sumsHead_of he hA
  obtain ⟨⟨lines, σc, hr⟩, -⟩ := id H.run
  have hk := (sumsHeadK hA hr).kit he (sumsVt_kit he)
  refine ((ProverX64V3Clmul.DispKit.head_step kitH2 hp hk).bind fun s1 h1 ↦ h1.elim (fun h ↦ sums_inl hp he hA H hr hpT hFP hms hSm hSi h) fun h ↦
    sums_pool hp he hA H hr h.T2 hSd hpT hFP hd hS h).mono fun st' ⟨lines', σ', E⟩ ↦ ⟨_, E.cut he hA H hr⟩

/-- **From the `BitFold`s built to the `AtInstance` stored** (`883 → 1239`). -/
theorem sums_883_1239 : Sums1239Stmt SumsH := fun hp he hH hA ↦ by
  have hH' := hH
  obtain ⟨-, -, -, -, hmal, hset, hfree, hmc⟩ := hH'
  refine (to1018 hp he hmal hset hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  exact (sums_1018_1153 hp he hH h).bind fun _ ⟨_, h⟩ ↦ seg_1153_1239 hp he hfree hmal hmc h

end

#guard_axioms sums_883_1239

end ProverX64V3Clmul.KeccakGkr.Prove
