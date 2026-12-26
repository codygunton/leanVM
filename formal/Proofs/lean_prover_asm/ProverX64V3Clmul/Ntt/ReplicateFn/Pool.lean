module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Lock
public import ProverX64V3Clmul.Ntt.ReplicateFn.Local
public import ProverX64V3Clmul.Ntt.ReplicateFn.Quiet
public import ProverX64V3Clmul.Ntt.ReplicateFn.Open
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.TaskRegions

/-!
# `replicate`'s pool path: the dispatch and the locks' release (x86-64)

`pool_drain`: from the opening (directive 95, `AtOpen`) to `IN_TASK`'s clear (351, `AtDone`), under the pool's one contract (`DrainSpecMachine`). The job (`replJob`) is one of
confined walks (`repl_run`). The view of `drain`'s call is `Open.Ctx.view`; the site's way to the call is `open_check` (`quietOpen_view`), and its wait (109 to 127) is `repl_quiet`.
What the pool's bytes are at the call follows from the entry's precondition (`RX.Pre.entryOk`, `RInv.callSince`, `poolThere_of_since`, `barFix_of_since`). After the wait both locks
are released without a wake and no payload. Workers may start at any time, so the workers' array and what the threads write need not be the entry's (`LateFree`).
The runtime goes from `σ1` to the dispatch's `σ'` (`RInv.drain`). `pool_path`: the lock and this.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture reads replStack)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange apart_symm get?_of_unwritten)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

/-! ## The run's invariant across `drain` -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- **Across a step of the runtime** that keeps the live blocks but the scratches' old lines (`RtStep`), hands
no block out but new lines (`NewLiveIn` with no `extra`), leaves the hole alone, and changes no byte the run may not change. -/
theorem RInv.drain {σ1 σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hi : RInv rt X σ1 X.sc.lines m.dmem)
    (hstep : RtStep rt X.T X.sc.tbs X.sc.off σ1 X.sc.lines σ' lines' m m')
    (hnl : NewLiveIn σ1 σ' X.T X.sc.lines lines' []) (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hsame : ∀ q, ¬ X.Chg q → m'.dmem.get? q = m.dmem.get? q) : RInv rt X σ' lines' m'.dmem := by
  obtain ⟨hrt, htls, hnewl, hlive, hown, hnewlive, hthr⟩ := hstep
  have hun : ∀ q, (m.dmem.get? q).isNone → (X.m0.dmem.get? q).isNone := fun q hu ↦ by
    rw [Option.isNone_iff_eq_none] at hu ⊢
    by_contra hne
    have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
    rw [hu] at this; cases this
  have hlift : ∀ q, RtMem σ1 X.T X.sc.lines m.dmem q → RtMem X.σ X.T X.sc.lines X.m0.dmem q := by
    rintro q (ho | hu | hl)
    · exact hi.own q ho
    · exact .inr (.inl (hun q hu))
    · exact .inr (.inr hl)
  refine ⟨fun q hq ↦ hk q (hi.kept q hq), fun q hq ↦ (hsame q hq).trans (hi.same q hq), hrt,
    fun b hb hnb ↦ hlive b (hi.live b hb hnb) fun i hi' he ↦
      hnb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', he.symm⟩),
    fun q ho ↦ ?_, htls, fun i hi' q hq ↦ hlift q (hnewl i hi' q hq), fun b hb hnb q hq ↦ ?_, fun b hb hc ↦ ?_,
    ⟨hthr.1.trans hi.threads.1, hthr.2.trans hi.threads.2⟩, fun q hq hu ↦ hh q hq (hi.hole q hq hu)⟩
  · rcases hown q ho with h' | h' | h'
    · exact hi.own q h'
    · exact .inr (.inl (hun q h'))
    · exact .inr (.inr h')
  · by_cases hb1 : b ∈ σ1.live
    · exact hi.newLive b hb1 hnb q hq
    · exact hlift q (hnewlive b hb hb1 q hq)
  · by_cases hb1 : b ∈ σ1.live
    · rcases hi.newIn b hb1 hc with hx | hx
      · cases hx
      · exact hnl b hb (.inr hx)
    · exact hnl b hb (.inl hb1)

/-- A byte of the memory the runtime may change along the run is one the run may change. -/
theorem RInv.rtMem_chg {σ1 : RtState} {d : DataMem} (hi : RInv rt X σ1 X.sc.lines d) {q : BitVec 64}
    (hq : RtMem σ1 X.T X.sc.lines d q) : X.Chg q := by
  rcases hq with ho | hu | hl
  · rcases hi.own q ho with h' | h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · refine .inr (.inr (.inl ?_))
    rw [Option.isNone_iff_eq_none] at hu ⊢
    by_contra hne
    have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
    rw [hu] at this; cases this
  · exact .inr (.inr (.inr hl))

/-- A byte off the runtime at the entry, mapped and in no scratch, is none the runtime may change along
the run. -/
theorem RInv.not_rtMem {σ1 : RtState} {d : DataMem} (hi : RInv rt X σ1 X.sc.lines d) {q : BitVec 64}
    (ho : ¬ X.σ.own q) (hm : (X.m0.dmem.get? q).isSome) (hsc : ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) :
    ¬ RtMem σ1 X.T X.sc.lines d q := fun hr ↦ by
  rcases hi.rtMem_chg hr with ((-) | ho' | hu | ⟨i, hi', hl⟩)
  · rcases hr with ho1 | hu | ⟨i, hi', hl⟩
    · rcases hi.own q ho1 with h' | h' | ⟨i, hi', hl⟩
      · exact ho h'
      · rw [Option.isNone_iff_eq_none] at h'; rw [h'] at hm; cases hm
      · exact hsc _ (RX.Pre.line_mem hi') hl
    · have := hi.kept q hm
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · exact hsc _ (RX.Pre.line_mem hi') hl
  · exact ho ho'
  · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hm; cases hm
  · exact hsc _ (RX.Pre.line_mem hi') hl

/-- The run's own writes are bytes the run may change. -/
theorem wr_chg {q : BitVec 64} (hq : X.Wr q) : X.Chg q := .inl hq

omit [Kraken.Labels] in
/-- **The captures are in the frame**, from `fb + 16`. -/
theorem reads_frame (hFnw : X.fb.toNat + 184 ≤ 2 ^ 64) {r : BitVec 64 × Nat} (hr : r ∈ reads X.env X.cap) :
    X.fb.toNat + 16 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ X.fb.toNat + 176 := by
  have key : ∀ (o n : Nat), 16 ≤ o → o + n ≤ 176 → X.fb.toNat + 16 ≤ (X.fb + BitVec.ofNat 64 o).toNat ∧
      (X.fb + BitVec.ofNat 64 o).toNat + n ≤ X.fb.toNat + 176 := fun o n h1 h2 ↦ by
    rw [toNat_add (by omega)]; omega
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 48 8 (by decide) (by decide)
  · exact key 88 40 (by decide) (by decide)
  · exact key 64 8 (by decide) (by decide)
  · exact key 23 1 (by decide) (by decide)
  · exact key 56 8 (by decide) (by decide)
  · exact key 72 8 (by decide) (by decide)
  · exact key 80 8 (by decide) (by decide)

omit [Kraken.Labels] in
/-- The `Pool`'s counter is in the `Pool`. -/
theorem counter_pool {p q : BitVec 64} (hq : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
  rw [add_off]
  exact inRange_add_lt (by unfold poolCounter poolBytes; omega)

omit [Kraken.Labels] in
/-- The two counts of joined workers are in the `Pool`. -/
theorem counts_pool {p q : BitVec 64} (hq : Counts p q) : InRange p poolBytes q := by
  rcases hq with hq | hq <;> obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq <;> rw [add_off]
  · exact inRange_add_lt (by unfold poolEntry poolBytes; omega)
  · exact inRange_add_lt (by unfold poolExited poolBytes; omega)

omit [Kraken.Labels] in
/-- A byte of the `Pool` off the counter's offsets is not the counter's. -/
theorem not_counter {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (hi' : i < 128 ∨ 136 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have hpc : poolCounter = 128 := rfl
  have e1 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + poolCounter := toNat_add (by omega)
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at hin
  omega

omit [Kraken.Labels] in
/-- A byte of the `Pool` off the counts' offsets is none of theirs. -/
theorem not_counts {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes) (h1 : i < 256 ∨ 264 ≤ i)
    (h2 : i < 384 ∨ 392 ≤ i) : ¬ Counts p (p + BitVec.ofNat 64 i) := by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add (by omega)
  rintro (hin | hin)
  · have e1 : (p + BitVec.ofNat 64 poolEntry).toNat = p.toNat + 256 := toNat_add (by unfold poolEntry; omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at hin
    omega
  · have e1 : (p + BitVec.ofNat 64 poolExited).toNat = p.toNat + 384 := toNat_add (by unfold poolExited; omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at hin
    omega

omit [Kraken.Labels] in
/-- The job's tasks and the threads leave room for the pool's counter. -/
theorem counterRoom (hw : X.cap.winBytes ≤ 2 ^ 64) (hT : workerBytes * X.T ≤ 2 ^ 64) : CounterRoom X.T (ntask X.cap) 0 := by
  have h1 : X.cap.chunks ≤ X.cap.msgLen := by unfold Capture.chunks ProverX64V3Clmul.Ntt.Replicate.chunk; omega
  have h2 : ntask X.cap ≤ X.cap.replicas * X.cap.msgLen := by
    unfold ntask; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  have h3 : 8 * (X.cap.replicas * X.cap.msgLen) ≤ 2 ^ 64 := hw
  unfold workerBytes at hT
  refine ⟨Nat.zero_le _, ?_⟩
  rcases Nat.le_total X.T (ntask X.cap / 4) with h | h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

end

/-! ## `drain`, the wait and the release -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- `replicate` at the opening `o`, for the check. -/
@[expose] def openCtx (X : RX) (Sd : Nat) (σ1 : RtState) (o : MachineData) : Open.Ctx where
  p := X.pool
  wp := X.wp
  F := X.fb + 8#64
  T := X.T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem X.pool 8)
  thr := σ1.thr
  C := openCert
  m := o

/-- **The dispatch**: from the opening (95) to `IN_TASK`'s clear (351), or a stop. -/
theorem pool_drain (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap)
    {kQ : Nat} (hpQ : Placed ReplicateClosure1Closure0.code kQ) {Smc : Nat} (hb : rt.budget ≤ Smc)
    (hd : DrainSpecMachine rt (replStack Smc) X.cell X.sc.off)
    (hSd : replStack Smc + drainFrame + 176 ≤ X.S) {σ1 : RtState} {st : MachineState}
    (hA : AtOpen k rt X σ1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' lc, AtDone k rt X σ' lc st') ∨ AtStop st') st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  have PP := h.poolPre hT
  have hpa0 := h.poolAt hT
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).2
  have hR : 0 < X.R := R_pos (t := 0) (by omega)
  have hst0 := h.stackOk
  have hS1 := hst0.1
  set d := st.data.dmem with hd0
  have hk0 : Kept X.m0.dmem d := hA.inv.kept
  have hPm : ∀ i < poolBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl ⟨hT, .inl (inRange_add_lt hi)⟩
  have hGS : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add_lt hi))))
  have hGnp : ∀ i < 8, ¬ PoolMem X.pool X.wp X.T X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi hp' ↦ (PP.statics _ hp').2 (inRange_add_lt hi)
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  -- The view of the call.
  set Sd := replStack Smc with hSd_def
  let KO := openCtx X Sd σ1 st.data
  set m := KO.view openFin (Host.addrOf (k + 109)) st.data with hm
  set M1 := m.dmem with hM1
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) st.data.regs
  have hF8 : X.fb + 8#64 - 8#64 = X.fb := BitVec.add_sub_cancel _ _
  have hrspm : rspOf m = X.fb := hvr.2.1.trans hF8
  have hrdi : reg m .rdi = X.pool := hvr.1
  have hret1 : retOf m = Host.addrOf (k + 109) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hr14m : reg m .r14 = X.pool := hmr .r14 (.var 1) (by simp [Open.callee]) rfl
  have hr12m : reg m .r12 = BitVec.ofNat 64 (2 ^ 63) := hmr .r12 (.lit 9223372036854775808) (by simp [Open.callee]) rfl
  have hrbpm : reg m .rbp = BitVec.ofNat 64 0 := (hmr .rbp (.var 27) (by simp [Open.callee]) rfl).trans hA.rbp
  have hrbxm : reg m .rbx = X.pool + BitVec.ofInt 64 536 := (hmr .rbx (.bin .add .W64 (.var 1) (.lit 536)) (by simp [Open.callee]) rfl).trans (Open.add_apply _ _)
  have hk1 : Kept d M1 := fun q hq ↦ Open.view_kept hq
  -- The words that the site writes on the way: the generation and `Pool::entry`.
  let G : BitVec 64 → Prop := fun q ↦ InRange X.pool 8 q ∨ InRange (X.pool + BitVec.ofNat 64 256) 8 q
  have hGp : ∀ q, G q → InRange X.pool poolBytes q := fun q hq ↦ hq.elim (fun hq ↦ by unfold InRange poolBytes at *; omega)
    fun hq ↦ BarFix.sub hq (show 256 + 8 ≤ poolBytes by decide) (show poolBytes ≤ 2 ^ 32 by decide)
  have hGo : ∀ i, 8 ≤ i → i < poolBytes → (i < 256 ∨ 264 ≤ i) → ¬ G (X.pool + BitVec.ofNat 64 i) := fun i h8 hi he hq ↦ by
    unfold NoWrap at hpnw
    unfold poolBytes at hpnw hi
    have e1 : (X.pool + BitVec.ofNat 64 i).toNat = X.pool.toNat + i := toNat_add (by omega)
    have e2 : (X.pool + BitVec.ofNat 64 256).toNat = X.pool.toNat + 256 := toNat_add (by omega)
    rcases hq with hq | hq
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1] at hq; omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e1, e2] at hq; omega
  have hs01 : SameOutside d M1 (fun q ↦ InRange X.fb 8 q ∨ G q) := fun q hq ↦ Open.viewMem_off fun hs ↦ by
    rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
    · exact absurd ho List.not_mem_nil
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · have hs : InRange (X.fb + 8#64 - 8#64) 8 q := hs
      rw [hF8] at hs
      exact hq (.inl hs)
  have hmdf : m.df = false := by
    rw [hm, Open.view_df]
    exact hA.df
  clear_value m
  have hfb8 : ∀ q, InRange X.fb 8 q → scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := fun q hq ↦ by
    refine ⟨h.fb_scratch hS (by unfold InRange at hq ⊢; omega), ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    omega
  have hlo : ∀ q, ¬ G q → (¬ scratch X.m0 X.S q ∨ X.fb.toNat + 8 ≤ q.toNat) → M1.get? q = d.get? q := fun q hg hq ↦
    hs01 q fun hin ↦ by
      rcases hin with hin | hin
      · rcases hq with hq | hq
        · exact hq (hfb8 q hin).1
        · have := (hfb8 q hin).2; omega
      · exact hg hin
  have inv1 : RInv rt X σ1 X.sc.lines M1 := hA.inv.writes h hk1 fun q hq ↦ hs01 q fun hin ↦
    hin.elim (fun hin ↦ hq (.inl (hfb8 q hin).1)) fun hin ↦ hq (.inr (.inr (.inr ⟨hT, .inl ⟨hT, .inl (hGp q hin)⟩⟩)))
  have hnS : ∀ q, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q → ¬ scratch X.m0 X.S q := fun q hq hs ↦
    (h.reads hq).1 (Trace.scratchRet_of_scratch hs)
  have hPW1 : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 256 ∨ 264 ≤ o) → WordAt d (X.pool + BitVec.ofNat 64 o) n v →
      WordAt M1 (X.pool + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_off]; exact hlo _ (hGo _ (by omega) (by omega) (by omega)) (.inl (hnS _ (hPm _ (by omega))))
  have hwin1 : ∀ q, InRange X.w X.winB q → M1.get? q = X.m0.dmem.get? q := fun q hq ↦
    (hlo q (fun hg ↦ (h.reads (.inl ⟨hT, .inl (hGp q hg)⟩)).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩)
      (.inl fun hs ↦ (h.region_byte RX.Pre.win_mem hq).1 (Trace.scratchRet_of_scratch hs))).trans (hA.win q hq)
  have hfr1 : ∀ q, FrameBytes X q → M1.get? q = d.get? q := fun q hq ↦
    hlo q (fun hg ↦ fb_not_reads h hS (frameBytes_fb hFnw hq) (.inl ⟨hT, .inl (hGp q hg)⟩)) (.inr (by have := (frameBytes_toNat hFnw hq).1; omega))
  -- The stack `drain` takes.
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst0.1
  have hfsd : (X.fb - BitVec.ofNat 64 (Sd + drainFrame)).toNat = X.fb.toNat - (Sd + drainFrame) :=
    toNat_sub_of (by omega)
  have hcallee : ∀ q, scratchRet m (Sd + drainFrame) q → scratch X.m0 X.S q :=
    fun q hq ↦ h.callee_scratch (Sr := Sd + drainFrame) (by omega) hrspm hq
  have hcalleeLt : ∀ q, scratchRet m (Sd + drainFrame) q → q.toNat < X.fb.toNat + 8 := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrspm, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfsd]; omega), hfsd] at hq
    omega
  -- Bytes off the runtime.
  have hoffRt : ∀ q, ¬ X.σ.own q → GotApart q 1 → (X.m0.dmem.get? q).isSome →
      (∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q :=
    fun q ho hg hm hsc ↦ ⟨fun ho1 ↦ by
        rcases inv1.own q ho1 with h' | h' | h'
        · exact ho h'
        · rw [Option.isNone_iff_eq_none] at h'; rw [h'] at hm; cases hm
        · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc h'; exact hsc s hs hqs,
      hg, fun i hi hin ↦ hin.elim (fun hc ↦ hsc _ (RX.Pre.cell_mem hi) hc) fun hl ↦ hsc _ (RX.Pre.line_mem hi) hl⟩
  have hgotS : ∀ q, scratchRet X.m0 X.S q → GotApart q 1 := fun q hr l hl i hi hin ↦ by
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin] at hr
    exact h.rtPre.2.2.2.2.2 l hl i hi hr
  have hoffS : ∀ q, scratchRet X.m0 X.S q → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q := fun q hr ↦
    hoffRt q (h.rtPre.2.2.2.1 q hr) (hgotS q hr) (RX.Pre.mapped_at hst0.2.2 hr) fun s hs hqs ↦ h.sc_stack hs hqs hr
  have hoffR : ∀ {r : BitVec 64 × Nat}, r ∈ X.rs ++ replRo → ∀ q, InRange r.1 r.2 q →
      (X.m0.dmem.get? q).isSome → OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines q := fun hr q hq hm ↦
    hoffRt q (h.region_byte hr hq).2.1 (h.region_byte hr hq).2.2 hm fun s hs hqs ↦ h.region_sc hr hs hq hqs
  -- The message held apart, a region.
  have hmsgR : ∀ p, X.cap.inPlace = false → InRange X.cap.msg (8 * X.cap.msgLen) p →
      reg X.m0 .rdx ≠ 0 ∧ InRange (reg X.m0 .rdx) (8 * X.msgW.length) p ∧ (X.m0.dmem.get? p).isSome := by
    intro p hip hq
    have hz : reg X.m0 .rdx ≠ 0 := fun hz ↦ by
      have : X.cap.inPlace = true := decide_eq_true hz
      rw [this] at hip; cases hip
    have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
    have hL : X.msgW.length = X.L := (h.msg hz).2
    have hmap := RX.Pre.mapped_at (h.msg_geo hR).1 hq
    rw [hm'] at hq
    exact ⟨hz, by rw [hL]; exact hq, hmap⟩
  have hJoff : ∀ p, replJ X.env X.cap p ∨ scratchRet m (Sd + drainFrame) p →
      OffRt σ1 X.T X.sc.tbs X.sc.off X.sc.lines p := by
    rintro p ((⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩) | hq)
    · have hrf := reads_frame hFnw hr
      have hnw : r.1.toNat + r.2 ≤ 2 ^ 64 := by omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at hq
      exact hoffS p (h.fb_scratchRet hS (by rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]; omega))
    · rw [h.capWin] at hq
      exact hoffR RX.Pre.win_mem p hq (RX.Pre.mapped_at h.winMapped hq)
    · obtain ⟨hz, hq', hm'⟩ := hmsgR p hip hq
      exact hoffR (RX.Pre.msg_mem hz) p hq' hm'
    · exact hoffS p (Trace.scratchRet_of_scratch (hcallee p hq))
  have hnJ : ∀ p, scratchRet m (Sd + drainFrame) p → ¬ replJ X.env X.cap p := by
    intro p hp' hj
    have hlt := hcalleeLt p hp'
    have hsr := Trace.scratchRet_of_scratch (hcallee p hp')
    rcases hj with ⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩
    · have hrf := reads_frame hFnw hr
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
      omega
    · rw [h.capWin] at hq
      exact (h.region_byte RX.Pre.win_mem hq).1 hsr
    · obtain ⟨hz, hq', -⟩ := hmsgR p hip hq
      exact (h.region_byte (RX.Pre.msg_mem hz) hq').1 hsr
  -- The job and its invariant.
  have hw : X.cap.dst.toNat + X.cap.winBytes ≤ 2 ^ 64 := by rw [h.capWin]; exact h.winNw
  have hcellW : ∀ i < 8, ¬ InRange X.cap.dst X.cap.winBytes (X.cell + BitVec.ofNat 64 i) := fun i hi hin ↦ by
    rw [h.capWin] at hin
    exact (h.reads (.inr (.inr (.inr (.inl (inRange_add_lt hi)))))).2.2.2
      ⟨_, List.mem_append_right _ RX.Pre.win_mem, hin⟩
  have hTR := taskRegions (c := X.cap) X.B hR hw hcellW
  have he := regions_commute hTR
  have hframe1 : FrameAt X M1 := hA.frame.of_agree hfr1
  have hinv : ReplInv X.env X.cap X.B X.cell M1 := by
    refine ⟨hframe1.cap, hR, ?_, hw, ?_, fun k' hk' ↦ ?_, fun r hr ↦ ?_, hcellW⟩
    · rw [h.capWin]; exact Mapped.of_kept h.winMapped inv1.kept
    · by_cases hz : reg X.m0 .rdx = 0
      · exact .inl ⟨decide_eq_true hz, by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]⟩
      · right
        have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
        have hL : X.msgW.length = X.L := (h.msg hz).2
        have ha := h.msg_apart hz
        have hnw := (h.entry (RX.Pre.msg_mem hz)).1.1
        rw [hL] at ha hnw
        refine ⟨decide_eq_false hz, by rw [hm']; exact hnw, ?_⟩
        rw [hm', h.capWin]
        unfold Apart at ha
        show (reg X.m0 .rdx).toNat + 8 * X.L ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ (reg X.m0 .rdx).toNat
        omega
    · have hms := msg_same h hR (n := 0) (Nat.zero_le _) inv1 (fun q hq ↦ (hwin1 q hq).trans rfl) hk'
      rw [show X.cap.msg = X.msgA from rfl, hms]
      show X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k') =
        some ((X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k')).getD 0)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.msg_geo hR).1 k' hk')
      rw [hv]
      rfl
    · have hrf := reads_frame hFnw hr
      rw [h.capWin]
      have hwf' := win_fb h hS
      show r.1.toNat + r.2 ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ r.1.toNat
      omega
  -- `drain`'s precondition.
  have hw0 := h.ready.1.2.2.1
  have hcell1 : WordAt M1 X.cell 8 0 :=
    inv1.readsW h (fun i hi ↦ ⟨.inr (.inr (.inr (.inl (inRange_add_lt hi)))), PP.cellApart i hi⟩) hw0
  have hvtM : (addrOf replicateVtableLabel, vtableCall + 8) ∈ replRo := by
    simp [replRo, vtableRegions, dispatchVtables, replicateVtables]
  have hvtC : ∀ i < vtableCall + 8, ¬ X.Chg (addrOf replicateVtableLabel + BitVec.ofNat 64 i) := fun i hi hc ↦ by
    have hq : InRange (addrOf replicateVtableLabel) (vtableCall + 8) (addrOf replicateVtableLabel + BitVec.ofNat 64 i) :=
      inRange_add_lt hi
    obtain ⟨hsr, ho, -⟩ := h.region_byte RX.Pre.vt_mem hq
    obtain ⟨hmap, hro⟩ := h.rodata _ RX.Pre.vt_mem_ro
    have hnw := (h.entry RX.Pre.vt_mem).1.1
    rcases hc with ((hs | he' | hwn | ⟨-, hpm | hpm⟩) | ho' | hu | hl)
    · exact hsr (Trace.scratchRet_of_scratch hs)
    · have hqi : InRange X.it 1 (addrOf replicateVtableLabel + BitVec.ofNat 64 i) := by
        rw [he']; simp [InRange]
      have hitnw : NoWrap X.it 1 := (h.entry RX.Pre.it_mem).1.1
      exact not_both_of_apart (h.regionsRo.cross' RX.Pre.it_rw (List.mem_append_right _ hvtM)) hitnw hnw hqi hq
    · exact not_both_of_apart (h.regionsRo.cross' RX.Pre.win_rw (List.mem_append_right _ hvtM)) h.winNw hnw hwn hq
    · exact (hro i hi).2 hpm
    · exact (h.late hT hpm).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.vt_mem, hq⟩
    · exact ho ho'
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
      exact h.region_sc RX.Pre.vt_mem hs hq hqs
  have hvt0 := h.vt (replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "")
    (by simp [replicateVtables])
  have hlab : (transformVtables.lookup replicateVtableLabel).getD "" = Replicate.replLabel := by decide
  rw [hlab] at hvt0
  have hvt1 : VtableSlotAt M1 (addrOf replicateVtableLabel) vtableCall (Kraken.label! Replicate.replLabel) :=
    ⟨hvt0.1.of_agree fun i hi ↦ by
      rw [add_off]; exact inv1.same _ (hvtC _ (by unfold vtableCall at *; omega)), hvt0.2⟩
  have hDP : DrainPre Sd X.T (replJob X.env X.cap) X.cell 0 0 m := by
    refine ⟨⟨by rw [hrspm]; omega, by rw [hrspm]; omega, ?_⟩, by rw [hrspm]; have := h.rsp16; omega, ?_,
      by rw [hrdi]; exact hpnw, by rw [hrdi]; exact hPW1 (by decide) hA.counter, ?_, hcell1, by omega,
      hmdf⟩
    · rw [hrspm]
      refine Mapped.of_kept (Mapped.of_kept (Mapped.sub hst0.2.2 (by rw [hfsd, hsb]; omega)
        (by rw [hfsd, hsb]; omega) (by rw [hsb]; omega)) hk0) hk1
    · exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.ready.1.1 fun i hi ↦
        inv1.reads h (.inr (.inl (inRange_add_lt hi))) (fun hp' ↦ (h.shared.1 _ hp') (.inl (inRange_add_lt hi)))
          (RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.ready.1.1)
            (inRange_add_lt (N := topoBytes) hi))
    · rw [hrdi]
      refine ⟨fun he' ↦ ?_, hPW1 (by decide) hA.data, hPW1 (by decide) hA.vt, hPW1 (by decide) hA.tasks, hvt1⟩
      have h48 : (X.fb + BitVec.ofNat 64 48).toNat = X.fb.toNat + 48 := toNat_add (by omega)
      have := congrArg BitVec.toNat he'
      change (X.fb + BitVec.ofNat 64 48).toNat = (0 : BitVec 64).toNat at this
      rw [h48] at this
      simp at this
  -- The job's bytes: none of the pool's, mapped.
  have hJx : ∀ p, replJ X.env X.cap p →
      ¬ PoolBytes X.σ X.T X.pool X.wp X.cell X.sc.tbs X.m0.dmem p ∧ (X.m0.dmem.get? p).isSome := by
    rintro p (⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩)
    · have hrf := reads_frame hFnw hr
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
      have hsr : scratchRet X.m0 X.S p :=
        h.fb_scratchRet hS (by rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]; omega)
      exact ⟨fun hb ↦ (h.shared.2.2.2.1 p hb).1 hsr, RX.Pre.mapped_at hst0.2.2 hsr⟩
    · rw [h.capWin] at hq
      exact ⟨fun hb ↦ (h.shared.2.2.2.1 p hb).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩,
        RX.Pre.mapped_at h.winMapped hq⟩
    · obtain ⟨hz, hq', hm'⟩ := hmsgR p hip hq
      exact ⟨fun hb ↦ (h.shared.2.2.2.1 p hb).2.2.2 ⟨_, List.mem_append_right _ (RX.Pre.msg_mem hz), hq'⟩, hm'⟩
  have hmsgJ : ∀ p, InRange X.cap.msg (8 * X.cap.msgLen) p → replJ X.env X.cap p := fun p hp ↦ by
    by_cases hz : reg X.m0 .rdx = 0
    · have hm : X.cap.msg = X.cap.dst := by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]
      have hwb : X.cap.winBytes = 8 * (X.cap.replicas * X.cap.msgLen) := rfl
      have : X.cap.msgLen ≤ X.cap.replicas * X.cap.msgLen := Nat.le_mul_of_pos_left _ hR
      rw [hm] at hp
      exact .inr (.inl (by unfold InRange at hp ⊢; omega))
    · exact .inr (.inr ⟨decide_eq_false hz, hp⟩)
  have hcellD : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inl (inRange_add_lt hi))))
  have hok : ReplOk X.env X.cap X.cell := by
    refine ⟨hR, hw, hinv.msg, fun r hr ↦ ?_, hinv.readsWin, fun p hp hpw ↦ ?_, hcellW, fun i hi hr ↦ ?_⟩
    · have := reads_frame hFnw hr
      unfold NoWrap; omega
    · rw [h.capWin] at hpw
      exact CallGot.not_apart ⟨"memcpy", List.mem_cons_self, hp⟩ (h.region_byte RX.Pre.win_mem hpw).2.2
    · rcases hr with hr | hr | hr
      · exact (hJx _ (.inl hr)).1 (.inl (hcellD i hi))
      · exact (hJx _ (hmsgJ _ hr)).1 (.inl (hcellD i hi))
      · exact CallGot.not_apart ⟨"memcpy", List.mem_cons_self, hr⟩ (h.reads (hcellD i hi)).2.2.1
  -- The pool's bytes at the call.
  have hanw := (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).2
  have hTb : 24 * X.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hWo : ∀ q, InRange (X.pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange X.wp (workerBytes * X.T) q → d.get? q = X.m0.dmem.get? q := fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
      have hpw : poolWorkers = 576 := rfl
      rw [add_off]
      exact hA.pool _ (by unfold poolBytes; omega) (by unfold PubOff; omega)
    · exact hA.arr q hq
  have harrG : ∀ q, InRange X.wp (workerBytes * X.T) q → ¬ G q := fun q hq hg ↦ not_inRange_of_apart PP.workers hpnw hanw hq (hGp q hg)
  have hL0 : CallSince X.T X.pool X.wp [] X.σ X.sc.lines X.m0.dmem σ1 X.sc.lines d := hA.inv.callSince hanw hWo
  have hL : CallSince X.T X.pool X.wp [] X.σ X.sc.lines X.m0.dmem σ1 X.sc.lines M1 := inv1.callSince hanw fun q hq ↦ by
    refine Eq.trans ?_ (hWo q hq)
    rcases hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
      have hpw : poolWorkers = 576 := rfl
      rw [add_off]
      exact hlo _ (hGo _ (by omega) (by unfold poolBytes; omega) (by omega)) (.inl (hnS _ (hPm _ (by unfold poolBytes; omega))))
    · exact hlo q (harrG q hq) (.inl (hnS q (.inl ⟨hT, .inr (.inl hq)⟩)))
  have I0 : PoolIdle X.pool X.wp X.T X.m0.dmem := PoolIdle.of_pre PP
  have hpw0 : WordAt d (X.pool + BitVec.ofNat 64 poolWorkers) 8 X.wp.toNat :=
    wordAt_pool (X := PubOff) hA.pool (by decide) (fun j _ ↦ by unfold PubOff poolWorkers; omega) I0.workers
  have hpl0 : WordAt d (X.pool + BitVec.ofNat 64 poolWorkersLen) 8 X.T :=
    wordAt_pool (X := PubOff) hA.pool (by decide) (fun j _ ↦ by unfold PubOff poolWorkersLen; omega) I0.len
  let K := waitCtx X.pool m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hE : EntryOk rt X.S X.σ X.T X.pool X.wp X.cell X.sc [] (replJob X.env X.cap).vtable X.m0 := h.entryOk
  have hSO : SiteOn X.m0 m X.S Sd X.pool K.Slot (fun _ ↦ False) :=
    ⟨hrdi, hDP.1, fun q hq ↦ Trace.scratchRet_of_scratch (hcallee q hq), fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hKS q)) False.elim⟩
  have hthere : PoolThere Sd X.T X.sc.tbs X.sc.off X.cell σ1 X.sc.lines (replJob X.env X.cap) X.wp m :=
    poolThere_of_since hT hE hL hSO (fun q hq ↦
        have hv : InRegions (X.sc.regions X.T ++ (X.rs ++ replRo)) q :=
          ⟨_, List.mem_append_right _ RX.Pre.vt_mem, BarFix.sub hq (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
        ⟨fun hm ↦ (h.reads (.inl hm)).2.2.2 hv, fun hl ↦ (h.late hT hl).2.2.2 hv⟩)
      inv1.keep (hPW1 (by decide) hpw0) (hPW1 (by decide) hpl0) fun q hq ↦ inv1.same q (h.ro_not_chg hT hq)
  -- The site at the opening.
  have hgs : ∀ q, scratchRet m (Sd + drainFrame) q → GotApart q 1 := fun q hq ↦ hgotS q (Trace.scratchRet_of_scratch (hcallee q hq))
  have hF9 : (X.fb + 8#64).toNat = X.fb.toNat + 8 := toNat_add (by omega)
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hA.inv.rtAt hthere hrdi (hrspm.trans hF8.symm) rfl rfl PP.workers hgs
    (by show Sd + drainFrame + 8 ≤ (X.fb + 8#64).toNat; rw [hF9]; omega) (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil)
    fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 : WordAt M1 (X.pool + BitVec.ofNat 64 poolEntry) 8 0 := by
    show WordAt m.dmem _ 8 0
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hMem : Open.Mem KO d := Open.mem_of hA.inv.rtAt (since_facts hT hE hL0 hA.inv.keep).live rfl hTb hpw0 hpl0
    (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
      have hq : InRange (X.fb + 8#64 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
      refine hk0 q (RX.Pre.mapped_at hst0.2.2 (Trace.scratchRet_of_scratch (hcallee q ?_)))
      unfold scratchRet
      rw [hrspm, ← hF8]
      exact hq
  have hgen : Open.Bytes d X.pool 8 KO.g0 := by
    have hw : WordAt d X.pool 8 (wordOf d X.pool 8) :=
      ⟨fun i hi ↦ hk0 _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 i (by unfold poolBytes; omega)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r14 [] openCert) st.data :=
    Open.sat_open (K := KO) (pR := .r14) (ps := []) hMem hA.rsp hA.r14 rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) hA.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 109)) st.data) openFin code k openHead 60 r st'
  have hopen : QuietOpen Host.exe rt Sd X.T X.wp σ1 K.Slot (fun _ ↦ False) st m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 109)) st.data) openFin code k openHead 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk open_check open_fixed hA.pc hSat rfl rfl
      (Nat.le_trans hb (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) PP.align (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) hA.shut
  have hJs : ∀ st₀, JO st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = X.pool →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g := by
    have hal : (reg (KO.view openFin (Host.addrOf (k + 109)) st.data) .rdi).toNat % 128 = 0 := by
      rw [show reg (KO.view openFin (Host.addrOf (k + 109)) st.data) .rdi = X.pool from hvr.1]
      exact PP.align
    rw [hm]
    exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 109)) st.data) hal hvr.1 hvr.2.1
  have hJ1 : JoinAt X.pool M1 := JoinAt.of_lock hpa0 (fun q hq ↦ hk1 q (hk0 q hq))
    (fun i hi hn ↦ (hlo _ (hGo i (by unfold PubOff at hn; omega) hi (by unfold PubOff at hn; omega)) (.inl (hnS _ (hPm i hi)))).trans (hA.pool i hi hn))
    (fun i hi ↦ inv1.reads h (hGS i hi) (hGnp i hi) ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa0).1 i hi)) hgnw
    hentry1 (hPW1 (by decide) hA.exited) (hPW1 (by decide) hA.lock)
  have hwinV : ∀ q, InRange X.w X.winB q → ¬ InRange (addrOf replicateVtableLabel) (vtableCall + 8) q := fun q hq hv ↦
    not_both_of_apart (h.regionsRo.cross' RX.Pre.win_rw (List.mem_append_right _ hvtM)) h.winNw (h.entry RX.Pre.vt_mem).1.1 hq hv
  have hJok : ∀ stk mem, JobOk (dispOf rt Sd X.T X.sc.tbs X.sc.off (replJob X.env X.cap) X.cell σ1 X.sc.lines 0 m K.Slot (fun _ ↦ False)
      (fun _ ↦ False) stk mem) (replJ X.env X.cap) (fun _ ↦ replR X.env X.cap) (regionsW (taskReg X.cap) (ntask X.cap)) := by
    intro stk mem
    refine ⟨fun q hj ↦ inv1.kept q (hJx q hj).2, fun q hj ↦ ?_, fun _ q _ hr ↦ hok.reads_j hr, fun c q _ hW ↦ ?_⟩
    · have hg := (hJoff q (.inl hj)).2.1
      obtain ⟨h1', h2'⟩ := free_byte (job := replJob X.env X.cap) (S' := Sd) (c0 := 0) (stk := stk) (mem := mem) (slot := K.Slot) (priv := fun _ ↦ False) (stop := fun _ ↦ False)
        hT hE hL hrdi (hJx q hj).1 hg not_false
      exact ⟨fun hs ↦ hnJ q (Trace.scratchRet_of_scratch hs) hj, h2', h1', hJoff q (.inl hj)⟩
    · obtain ⟨t, -, -, ht, hr⟩ := (regionsW_iff c q).mp hW
      have hq := taskReg_win ht hR hw hr
      have hj : replJ X.env X.cap q := .inr (.inl hq)
      rw [h.capWin] at hq
      exact ⟨hj, free_write (hJx q hj).1 (hJoff q (.inl hj)).2.1
        (fun hv ↦ hwinV q hq (BarFix.sub hv (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)))
        (fun hr' ↦ hnJ q (BarFix.ret hDP.1 hr').1 hj) (hKS q) fun hi ↦ h.ro hT q hi ⟨_, RX.Pre.win_rw, hq⟩⟩
  -- The site's wait.
  have hKok : K.Ok := ⟨hr14m, show Reg64.r14 ≠ .rsp from nofun, by
    show X.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpnw
    unfold poolExited
    omega,
    fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  have hDA : DispatchAt rt Sd X.T X.sc.tbs X.sc.off (replJob X.env X.cap) X.cell σ1 X.sc.lines X.wp st m K.Slot (fun _ ↦ False) (Host.addrOf (k + 127))
      JO (Quiet.Inv K (k + 109) waitTable) (fun _ ↦ False) := {
    pre := hDP
    cellEq := h.ready.1.2.2.2.2.1
    rtAt := inv1.rtAt
    tls := inv1.tls
    cells := h.ready.2.1
    loc := fun q hq ↦ hoffS q (Trace.scratchRet_of_scratch (hcallee q hq))
    there := hthere
    room := counterRoom (X := X) (by omega) (by unfold NoWrap at hanw; omega)
    entry0 := by rw [hrdi]; exact hJ1.entry
    exited0 := by rw [hrdi]; exact hJ1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      exact repl_quiet hp hJs hKok hr12m hret1
    stops := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
    slots := fun _ _ ↦ slotsOk_of_since hT hE hL hSO fun q hq ↦ hk1 q (hk0 q hq)
    pool := fun _ _ ↦ barFix_of_since hT hE hL hSO }
  refine Eventually.bind (ClaimRunIn.dispatch hd hDA (repl_run hpQ hb hok) (regions_confinedR hTR fun _ ↦ hok.cellR)
    (fun _ _ _ _ hc q hW ↦ regions_apartR hTR (fun _ _ ht _ hr ↦ hok.reads_apart ht hr) hc q hW) hJok
    fun _ _ _ hr hm ↦ replInv_of_reads hinv (fun q hq ↦ hr q (.inl hq)) hm) fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hpc3, hI3, ⟨jw, hwait⟩, ⟨σ', lines', hend⟩, hwoken⟩
  · exact hstop.elim
  obtain ⟨hrsp3, hregs3, hdf3⟩ := repl_out hp hI3 hpc3
  have hpost := hend.post (Keep := True)
  have hran := DrainPost.ranInOrder (upToBlocks_eq _) he.upTo hpost
  obtain ⟨⟨cs, ht0, hso⟩, hstep, -, hnew, hhole, hsv3, -⟩ := hend
  set M2 := st3.data.dmem with hM2
  replace hso : SameOutside _ M2 _ := hso
  have hsv3 : ∀ q, (M1.get? q).isSome → (M2.get? q).isSome := hsv3.2
  -- What the pool's threads may write, in the entry's terms.
  have hfree : ∀ q, LateFree σ1 X.wp X.T X.sc.tbs q → LateMem X.σ X.T X.sc.tbs q ∨ InRange X.wp (workerBytes * X.T) q := fun q hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · exact .inl (lateMem_same inv1.threads hq)
    · refine .inr ?_
      unfold InRange at hq ⊢
      unfold NoWrap workerBytes at *
      bv_omega
  have hfreeR : ∀ q, LateFree σ1 X.wp X.T X.sc.tbs q → ¬ scratchRet X.m0 X.S q ∧ ¬ InRegions (X.rs ++ replRo) q ∧ ¬ InRange X.pool poolBytes q ∧
      ¬ InRange (addrOf globalPanicCountLabel) 8 q := fun q hq ↦ by
    rcases hfree q hq with hq | hq
    · obtain ⟨h1, -, -, h4⟩ := h.late hT hq
      obtain ⟨h5, -, -, h8⟩ := h.ready.2.2.1 hT q hq
      exact ⟨h1, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩, h5, h8⟩
    · obtain ⟨h1, -, -, h4⟩ := h.reads (.inl ⟨hT, .inr (.inl hq)⟩)
      exact ⟨h1, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hin⟩, not_inRange_of_apart PP.workers hpnw hanw hq,
        (PP.statics q ⟨hT, .inr (.inl hq)⟩).2⟩
  -- What `drain` keeps.
  have hkD : ∀ q, ¬ scratch m (Sd + drainFrame) q → ¬ InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q → ¬ Counts X.pool q →
      ¬ RtMem σ1 X.T X.sc.lines M1 q → ¬ LateFree σ1 X.wp X.T X.sc.tbs q → ¬ InRange X.w X.winB q → M2.get? q = M1.get? q := fun q e1 e2 e0 e3 e5 e4 ↦ by
    rw [hso q fun hc ↦ by
      rcases hc with hc | (hc | hc) | hc | hc
      · exact e1 hc
      · rw [hrdi] at hc; exact e2 hc
      · rw [hrdi] at hc; exact e0 hc
      · exact e5 hc
      · exact e3 hc.1]
    exact runClaims_get?_of (regions_confined hTR).1 (fun c hc ↦ by
      obtain ⟨t, -, -, ht, hr⟩ := (regionsW_iff c q).mp hc
      exact e4 (by rw [← h.capWin]; exact taskReg_win ht hR hw hr)) cs M1
  have hsc' : ∀ q, scratch m (Sd + drainFrame) q → scratch X.m0 X.S q ∧ q.toNat < X.fb.toNat + 8 := fun q hq ↦
    ⟨hcallee q (Trace.scratchRet_of_scratch hq), hcalleeLt q (Trace.scratchRet_of_scratch hq)⟩
  have hsame2 : ∀ q, ¬ X.Chg q → M2.get? q = M1.get? q := fun q hq ↦
    hkD q (fun hs ↦ hq (.inl (.inl (hsc' q hs).1)))
      (fun hc ↦ hq (.inl (.inr (.inr (.inr ⟨hT, .inl ⟨hT, .inl (counter_pool hc)⟩⟩)))))
      (fun hc ↦ hq (.inl (.inr (.inr (.inr ⟨hT, .inl ⟨hT, .inl (counts_pool hc)⟩⟩)))))
      (fun hr ↦ hq (inv1.rtMem_chg hr)) (fun hf ↦ hq (.inl (.inr (.inr (.inr ⟨hT, (hfree q hf).elim .inr fun ha ↦ .inl ⟨hT, .inr (.inl ha)⟩⟩))))) (fun hw' ↦ hq (.inl (.inr (.inr (.inl hw')))))
  have inv2 : RInv rt X σ' lines' M2 := inv1.drain (m' := { m with dmem := M2 }) hstep hnew hsv3 hhole hsame2
  have hkDr : ∀ q, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q → (X.m0.dmem.get? q).isSome →
      ¬ InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q → ¬ Counts X.pool q →
      ¬ LateFree σ1 X.wp X.T X.sc.tbs q → M2.get? q = M1.get? q := fun q hq hm hc hc' hf ↦
    hkD q (fun hs ↦ (h.reads hq).1 (Trace.scratchRet_of_scratch (hsc' q hs).1)) hc hc'
      (inv1.not_rtMem (h.reads hq).2.1 hm fun s hs hqs ↦ (h.reads hq).2.2.2 ⟨s, List.mem_append_left _ hs, hqs⟩) hf
      fun hw' ↦ (h.reads hq).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw'⟩
  have hkDb : ∀ q, InRange X.fb 184 q → X.fb.toNat + 8 ≤ q.toNat → M2.get? q = M1.get? q := fun q hq hle ↦ by
    have hsr := h.fb_scratchRet hS hq
    refine hkD q (fun hs ↦ by have := (hsc' q hs).2; omega)
      (fun hc ↦ fb_not_reads h hS hq (.inl ⟨hT, .inl (counter_pool hc)⟩))
      (fun hc ↦ fb_not_reads h hS hq (.inl ⟨hT, .inl (counts_pool hc)⟩))
      (inv1.not_rtMem (h.rtPre.2.2.2.1 q hsr) (RX.Pre.mapped_at hst0.2.2 hsr) fun s hs hqs ↦ h.sc_stack hs hqs hsr)
      (fun hf ↦ (hfreeR q hf).1 hsr) fun hw' ↦ (h.region_byte RX.Pre.win_mem hw').1 hsr
  have hkDf : ∀ q, FrameBytes X q → M2.get? q = M1.get? q := fun q hq ↦
    hkDb q (frameBytes_fb hFnw hq) (by have := (frameBytes_toNat hFnw hq).1; omega)
  -- The window after `drain`: the tasks run in order.
  obtain ⟨⟨cs', d', ht', hd', hso'⟩, -, -⟩ := hran
  replace hso' : SameOutside d' M2 _ := hso'
  have hwin2 : ∀ q, InRange X.w X.winB q →
      M2.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q := fun q hq ↦ by
    have hnot : ¬ (DrainFrame Sd σ1 X.T X.sc.lines m q ∨ LateFree σ1 X.wp X.T X.sc.tbs q) := by
      rintro ((hs | (hc | hc) | hrm) | hf)
      · exact (h.region_byte RX.Pre.win_mem hq).1 (Trace.scratchRet_of_scratch (hsc' q hs).1)
      · rw [hrdi] at hc
        exact (h.reads (.inl ⟨hT, .inl (counter_pool hc)⟩)).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩
      · rw [hrdi] at hc
        exact (h.reads (.inl ⟨hT, .inl (counts_pool hc)⟩)).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩
      · exact inv1.not_rtMem (h.region_byte RX.Pre.win_mem hq).2.1 (RX.Pre.mapped_at h.winMapped hq)
          (fun s hs hqs ↦ h.region_sc RX.Pre.win_mem hs hq hqs) hrm
      · exact (hfreeR q hf).2.1 ⟨_, RX.Pre.win_mem, hq⟩
    rw [hso' q hnot, hd', runClaims_regions (f := task X.cap X.B) (n := ntask X.cap) ht']
    obtain ⟨e1, e2⟩ := hTR.tasksRun_get? M1 q
    obtain ⟨f1, f2⟩ := hTR.tasksRun_get? X.m0.dmem q
    by_cases hex : ∃ t < ntask X.cap, taskReg X.cap t q
    · obtain ⟨t, ht, hr⟩ := hex
      rw [e1 t ht hr, f1 t ht hr]
      show (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q =
        (bytesWrite X.cap.copyDst (taskB X.cap X.B) (taskSz X.cap) t _).get? q
      rw [get?_bytesWrite _ _ _ (taskSz_le _ t), get?_bytesWrite _ _ _ (taskSz_le _ t),
        ite_eq_left (show bytesReg X.cap.copyDst (taskSz X.cap) t q from hr),
        ite_eq_left (show bytesReg X.cap.copyDst (taskSz X.cap) t q from hr)]
    · have hn : ∀ t < ntask X.cap, ¬ taskReg X.cap t q := fun t ht hr ↦ hex ⟨t, ht, hr⟩
      rw [e2 hn, f2 hn]
      exact hwin1 q hq
  -- The `Pool` at the end of the wait: the counts have changed, the locks and the payload have not.
  have hP2 : ∀ {o n v : Nat}, 392 ≤ o → o + n ≤ poolBytes → WordAt M1 (X.pool + BitVec.ofNat 64 o) n v →
      WordAt M2 (X.pool + BitVec.ofNat 64 o) n v := fun ho hon hw' ↦ hw'.of_agree fun j hj ↦ by
    rw [add_off]
    exact hkDr _ (hPm _ (by omega)) ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).1 _ (by omega))
      (not_counter hpnw (by omega) (.inr (by omega))) (not_counts hpnw (by omega) (.inr (by omega)) (.inr (by omega)))
      fun hf ↦ (hfreeR _ hf).2.2.1 (inRange_add_lt (by omega))
  have hpM2 : Mapped M2 X.pool poolBytes := fun i hi ↦ hsv3 _ (hJ1.mapped i hi)
  have hgpcM2 : NoPanic M2 := hJ1.noPanic.of_agree fun i hi ↦
    hkDr _ (hGS i hi) ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa0).1 i hi) (fun hc ↦ hGnp i hi ⟨hT, .inl (counter_pool hc)⟩)
      (fun hc ↦ hGnp i hi ⟨hT, .inl (counts_pool hc)⟩) fun hf ↦ (hfreeR _ hf).2.2.2 (inRange_add_lt hi)
  -- The registers.
  have hr14_3 : reg st3.data .r14 = X.pool := (hregs3 .r14 (by simp)).trans hr14m
  have hrbp3 : reg st3.data .rbp = BitVec.ofNat 64 0 := (hregs3 .rbp (by simp)).trans hrbpm
  have hrbx3 : reg st3.data .rbx = X.pool + BitVec.ofInt 64 536 := (hregs3 .rbx (by simp)).trans hrbxm
  have hrsp3' : reg st3.data .rsp = X.fb + 8#64 := by
    show rspOf st3.data = _; rw [hrsp3, hrspm]
  -- The locks' release (127).
  let env5 : Env := { Env.ofMachine st3.data [(X.pool, poolBytes), (addrOf globalPanicCountLabel, 8)] with
    roRegions := [1] }
  have h12 : Apart X.pool poolBytes (addrOf globalPanicCountLabel) 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hGnp i hi ⟨hT, .inl hin⟩
  have hwf5 : env5.WFRo := by
    refine Env.wf_of_ro (env := env5) ⟨⟨hpM2, hpnw⟩, ⟨hgpcM2.1, hgnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne e1 e2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    have hr0 : r = 0 := by simp only [env5, List.mem_singleton] at hr; omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases e1; cases e2
    exact h12
  have hLg : env5.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt M2 (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hgpcM2)
  have hL544 : env5.load 0 544 4 = BitVec.ofNat 64 0 := eval_load (hP2 (by decide) (by decide) hJ1.panicFutex)
  have hL548 : env5.load 0 548 1 = BitVec.ofNat 64 0 := eval_load (hP2 (by decide) (by decide) hJ1.panicPoison)
  have hL536 : env5.load 0 536 4 = BitVec.ofNat 64 1 := eval_load (hP2 (by decide) (by decide) hJ1.lock)
  have hL552 : env5.load 0 552 8 = BitVec.ofNat 64 0 := eval_load (hP2 (by decide) (by decide) hJ1.payload)
  have hm5' : Match env5 unlockS st3.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show reg st3.data .r14 = X.pool + BitVec.ofInt 64 0; rw [hr14_3, Trace.add_ofInt_zero],
        by show reg st3.data .rbx = X.pool + BitVec.ofInt 64 536; exact hrbx3, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  have c_g : gpcU.eval env5 = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env5.load 1 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))
      (UnOp.apply (.zext .W8) .W32 (env5.load 0 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env5 = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env5.load 0 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env5 = false := by
    show CmpOp.apply .eq .W32 (env5.load 0 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.eval env5 = true := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env5.load 0 552 8) (env5.load 0 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hL552]; decide
  have c_wp : wpU.eval env5 = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st3.data .rbp) (reg st3.data .rbp))
      (BitVec.ofNat 64 0)) = false
    rw [hrbp3]; decide
  refine walk_cases hp wUnlock hwf5
    (fun lf hlf ↦ retOk_of_isAt (unlockLeaves _ wUnlock lf hlf).1) hpc3 hm5' fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (unlockLeaves _ wUnlock lf hlf).2 with ⟨hst6, hmem6, hwi6, hk6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev := mem_of_allOf hcs6 hcin
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev; cases hev
    · rw [c_pp] at hev; cases hev
    · rw [c_pl] at hev; cases hev
    · rw [c_l2] at hev; cases hev
    · rw [c_np] at hev; cases hev
    · rw [c_wp] at hev; cases hev
  rw [hst6] at hpc6
  -- At `IN_TASK`'s clear (351).
  set M6 := st6.data.dmem with hM6
  have hb0 : env5.regions[0]? = some (X.pool, poolBytes) := rfl
  have h26o : ∀ q, ¬ InRange X.pool poolBytes q → M6.get? q = M2.get? q := fun q hq ↦
    get?_of_unwritten hm6 hwf5 hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hq hin
  have hd6p : ∀ i < poolBytes, ¬ ((536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)) →
      M6.get? (X.pool + BitVec.ofNat 64 i) = M2.get? (X.pool + BitVec.ofNat 64 i) := fun i hi hj ↦ by
    exact region_byte hm6 hb0 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])
  have hk26 : Kept M2 M6 := fun q hq ↦ hm6.kept_ro hwf5 q hq
  have hw6 : ∀ {o n : Nat}, o + n ≤ poolBytes → wroteAt 0 o n (.lit 0) lf.S.mem = true →
      WordAt M6 (X.pool + BitVec.ofNat 64 o) n 0 := fun ho hw' ↦
    wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (hm6.bytesAt_write hb0 ho (wroteAt_get hw'))
      (Nat.pow_pos (by decide))
  have hnpf : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
    fb_not_reads h hS hq (.inl ⟨hT, .inl hin⟩)
  have harr6 : ∀ q, InRange X.wp (workerBytes * X.T) q → M6.get? q = M2.get? q := fun q hq ↦ h26o q (not_inRange_of_apart PP.workers hpnw hanw hq)
  have hP6 : ∀ {o n v : Nat}, o + n ≤ poolBytes ∧ (o + n ≤ 536 ∨ 540 ≤ o ∧ o + n ≤ 544 ∨ 548 ≤ o ∧ o + n ≤ 552 ∨ 560 ≤ o) →
      WordAt M2 (X.pool + BitVec.ofNat 64 o) n v → WordAt M6 (X.pool + BitVec.ofNat 64 o) n v := fun hon hw' ↦ hw'.of_agree fun j hj ↦ by
    rw [add_off]
    exact hd6p _ (by omega) (by omega)
  have hrsp6 : rspOf st6.data = X.fb + 8#64 := by
    show reg st6.data .rsp = _
    rw [reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hk6 (List.mem_singleton_self _)]
    exact hrsp3'
  refine .done _ (.inl ⟨σ', lines', hpc6, hrsp6, hm6.df.trans hdf3, ?_, ?_, ?_,
    fun _ ↦ ?_, fun _ ↦ ?_, fun q hq ↦ ?_⟩)
  · refine inv2.writes h hk26 fun q hq ↦ h26o q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, .inl ⟨hT, .inl hin⟩⟩)))
  · exact hA.frame.of_agree fun q hq ↦ (h26o q (hnpf q (frameBytes_fb hFnw hq))).trans ((hkDf q hq).trans (hfr1 q hq))
  · refine fun j hj ↦ bytesAt_fb (fun i hi ↦ ?_) hA.itSlot j hj
    have hi8 : i < 8 := by simpa using hi
    have hq : InRange X.fb 184 (X.fb + BitVec.ofNat 64 (24 + i)) := inRange_add_lt (by omega)
    have hle : X.fb.toNat + 8 ≤ (X.fb + BitVec.ofNat 64 (24 + i)).toNat := by rw [toNat_add (by omega)]; omega
    exact (h26o _ (hnpf _ hq)).trans ((hkDb _ hq hle).trans (hlo _ (fun hg ↦ hnpf _ hq (hGp _ hg)) (.inr hle)))
  · -- The `Pool` is idle: `entry` is closed, with the workers that joined.
    have j5 : ∀ {o : Nat}, WordAt M6 (X.pool + BitVec.ofNat 64 o) 4 0 → WordAt M6 (X.pool + BitVec.ofNat 64 (o + 4)) 1 0 →
        WordAt M6 (X.pool + BitVec.ofNat 64 o) 5 0 := fun h1 h2 ↦ ProverX64V3Clmul.Runtime.WordAt.zero_append h1 (by rw [add_off]; exact h2)
    have hwe := hwait.1
    rw [hrdi] at hwe
    exact ⟨j5 (hw6 (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) (hP2 (by decide) (by decide) hJ1.poison)),
      j5 (hw6 (by decide) (by rw [hmem6]; decide)) (hP6 (by decide) (hP2 (by decide) (by decide) hJ1.panicPoison)),
      hw6 (by decide) (by rw [hmem6]; decide), ⟨_, Nat.le_add_right _ _, hP6 (by decide) hwe⟩,
      hP6 (by decide) (hP2 (by decide) (by decide) (hPW1 (by decide) hpw0)), hP6 (by decide) (hP2 (by decide) (by decide) (hPW1 (by decide) hpl0))⟩
  · -- What has changed in the workers' array: workers have started.
    have hpt : WordAt M1 (X.pool + BitVec.ofNat 64 poolWorkers) 8 X.wp.toNat := hPW1 (by decide) hpw0
    have h12 : CallSince X.T X.pool X.wp [] σ1 X.sc.lines M1 σ' lines' M2 := CallSince.dispatch (m' := { m with dmem := M2 }) hstep (fun q _ hq ↦ hsv3 q hq)
      ((hP2 (by decide) (by decide) hpt).2.trans hpt.2.symm) fun i hi ho ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · -- Worker 0 is the dispatcher: no thread writes its entry.
          have hk0' : ∀ j < workerBytes, M2.get? (X.wp + BitVec.ofNat 64 j) = M1.get? (X.wp + BitVec.ofNat 64 j) := fun j hj ↦ by
            have hq : InRange X.wp (workerBytes * X.T) (X.wp + BitVec.ofNat 64 j) := inRange_add_lt (by unfold workerBytes at *; omega)
            have hnp : ¬ InRange X.pool poolBytes (X.wp + BitVec.ofNat 64 j) := not_inRange_of_apart PP.workers hpnw hanw hq
            refine hkDr _ (.inl ⟨hT, .inr (.inl hq)⟩) (RX.Pre.mapped_at (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).1 hq) (fun hc ↦ hnp (counter_pool hc))
              (fun hc ↦ hnp (counts_pool hc)) ?_
            rintro (hf | ⟨i, h0, hi, hf⟩)
            · exact (h.ready.2.2.1 hT _ (lateMem_same inv1.threads hf)).2.1 hq
            · unfold InRange at hf
              unfold NoWrap workerBytes at *
              bv_omega
          have ho1 : WordAt M1 (onceAddr X.wp 0) 4 0 := ho.of_agree fun j hj ↦ by
            unfold onceAddr workerOnce
            rw [Nat.mul_zero, Nat.zero_add, add_off]
            exact (hk0' _ (by unfold workerBytes; omega)).symm
          refine .inl ⟨ho1, ?_⟩
          unfold threadOf
          rw [Nat.mul_zero]
          congr 1
          refine wordOf_congr fun j hj ↦ ?_
          rw [add_off]
          exact hk0' _ (by unfold workerBytes; omega)
        · by_cases ho1 : WordAt M1 (onceAddr X.wp i) 4 0
          · exact .inl ⟨ho1, ((hwoken i h0 hi).1 ho1).2⟩
          · exact .inr ⟨h0, (hwoken i h0 hi).2 ho1 ho⟩
    refine (hL.trans h12).trans (.write hk26 hanw fun q hq ↦ ?_)
    rcases hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
      have hpw : poolWorkers = 576 := rfl
      rw [add_off]
      exact hd6p _ (by unfold poolBytes; omega) (by omega)
    · exact harr6 q hq
  · exact (h26o q fun hin ↦ (h.reads (.inl ⟨hT, .inl hin⟩)).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans
      (hwin2 q hq)

/-- **The pool's path**: from `POOL`'s test (68) with two tasks and two threads, the lock and the dispatch, to `IN_TASK`'s clear (351), or a stop. -/
theorem pool_path (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap)
    {kQ : Nat} (hpQ : Placed ReplicateClosure1Closure0.code kQ) {Smc : Nat} (hb : rt.budget ≤ Smc)
    (hd : DrainSpecMachine rt (replStack Smc) X.cell X.sc.off)
    (hSd : replStack Smc + drainFrame + 176 ≤ X.S) {σ1 : RtState} {st : MachineState} (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' lc, AtDone k rt X σ' lc st') ∨ AtStop st') st :=
  Eventually.bind (pool_open hp h hS hT hA) fun _ h1 ↦ pool_drain hp h hS hT hN hpQ hb hd hSd h1

end

end ProverX64V3Clmul.Ntt.ReplicateFn
