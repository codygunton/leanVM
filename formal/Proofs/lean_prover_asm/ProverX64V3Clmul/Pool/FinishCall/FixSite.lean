module

public import ProverX64V3Clmul.Pool.FinishCall.FixPre
public import ProverX64V3Clmul.Pool.FinishCall.FixLock
public import ProverX64V3Clmul.Pool.FinishCall.FixWait
public import ProverX64V3Clmul.Pool.Fixups.Local
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.ThereOf

/-!
# The first pass of `finish`: the dispatch (x86-64)

- `FinG.Pub`: the memory with the fixups' job published, from the store that opens the dispatch to `drain`'s call;
- `FinG.Pub.since`, `FinG.jobOk`, `FinG.drainPre`: what the pool's one contract asks of the site's memory;
- `FinG.fix_pool`: from the opening (`3763`) to the end of the site's wait (`3793`) under `DrainSpecMachine`: the window up to `drain`'s call by its
  certificate (`FixWait`), the wait by `fix_quiet`, the claims by the trampoline's confined walk (`fixups_dispatch`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall.Fix (fixVt LockOut HeadOut SitePlace)

namespace FinG

@[expose] public section

section
variable [Kraken.Labels] (F : FinG)

/-- The task count. -/
abbrev nT : Nat := Fix.nTasksOf F.L F.T

/-- The fixups' job. -/
abbrev fixJob (sb : BitVec 64 → Prop) : Job := finishFixupsJob (F.fixF sb).data (addrOf fixVt) (F.fixF sb).w (F.fixF sb).L

/-- **The memory `d` with the fixups' job published**, `Pool::entry` aside: a memory of the pass (`Near`), the environment's words, the frame's words
that `finish` reads after the pass, the `Pool` as at `L567` but at the publication's offsets, and there the job, the counter and `Pool::exited` `0`,
the dispatch lock taken; its address in the frame. -/
structure Pub (sb : BitVec 64 → Prop) (d : DataMem) : Prop where
  near : F.Near d
  env : FinishFixupsEnvAt (F.fixF sb) d
  words : FWords (64 :: finOs) F.R F.d d
  pool : ∀ i < poolBytes, ¬ PubOff i → d.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i)
  data : WordAt d (F.p + BitVec.ofNat 64 poolJob) 8 (F.R + BitVec.ofNat 64 704).toNat
  vt : WordAt d (F.p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf fixVt).toNat
  tasks : WordAt d (F.p + BitVec.ofNat 64 (poolJob + 16)) 8 F.nT
  counter : WordAt d (F.p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (F.p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (F.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  lockAddr : WordAt d (F.R + BitVec.ofNat 64 80) 8 (F.p + BitVec.ofNat 64 poolDispatchLock).toNat

/-- The bytes that the window up to `drain`'s call writes: the return slot, the generation, `Pool::entry`. -/
def WinW (q : BitVec 64) : Prop :=
  InRange (F.R - 8#64) 8 q ∨ InRange F.p 8 q ∨ InRange (F.p + BitVec.ofNat 64 256) 8 q

/-- `segments::run` at the opening `o`, for the check of the window. -/
def openCtx (o : MachineData) : Open.Ctx where
  p := F.p
  wp := F.wp
  F := F.R
  T := F.T
  N := F.Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem F.p 8)
  thr := F.σ.thr
  C := openCert
  m := o

end

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {d d' : DataMem}

/-! ## Places -/

theorem FinPre.sitePlace (h : F.FinPre rt) (hT : 2 ≤ F.T) : SitePlace F.S F.R F.p where
  frame := h.stack.frame
  pool q hq := by
    have hm : PoolMem F.p F.wp F.T F.d q := ⟨hT, .inl hq⟩
    exact ⟨(h.pool_clean hT hm).2.2.1, (h.poolPre hT).not_statics hm⟩
  stat q hq := (h.stat_still (.inl hq)).stk
  poolNw := h.pool.pub.poolNw
  panicNw := h.pool.pub.panicNw

/-- `drain`'s stack and the return slot are in `run`'s stack. -/
theorem FinPre.drain_stk (h : F.FinPre rt) {m : MachineData} (hrsp : rspOf m = F.R - 8#64) {q : BitVec 64}
    (hq : scratchRet m (F.Sd + drainFrame) q) : stk F.R F.S q := by
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  refine wakeSt_stk h.stack.frame (Sw := F.Sd + drainFrame) (by omega) ?_
  unfold scratchRet at hq
  rwa [hrsp] at hq

/-- They are below the frame's first word. -/
theorem FinPre.drain_below (h : F.FinPre rt) {m : MachineData} (hrsp : rspOf m = F.R - 8#64) {q : BitVec 64}
    (hq : scratchRet m (F.Sd + drainFrame) q) : q.toNat < F.R.toNat := by
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  have hlo := h.stack.frame.lo
  have hhi := h.stack.frame.hi
  have e := h.stack.frame.wakeSt_toNat (Sw := F.Sd + drainFrame) (by omega)
  unfold scratchRet at hq
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
  omega

theorem FinPre.frame_byte (h : F.FinPre rt) {o : Nat} (ho : o < 2448) :
    (F.R + BitVec.ofNat 64 o).toNat = F.R.toNat + o ∧ stk F.R F.S (F.R + BitVec.ofNat 64 o) := by
  refine ⟨h.stack.frame.off_toNat ho, ?_⟩
  have := h.stack.frame.frame_stk (i := o + 8) (by omega)
  rwa [fr_add] at this

theorem FinPre.pool_nw (h : F.FinPre rt) (hT : 2 ≤ F.T) : NoWrap F.p poolBytes := (PoolAt.bytes (h.poolPre hT).pool).2

theorem FinPre.arr_not_pool (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : InRange F.wp (workerBytes * F.T) q) : ¬ InRange F.p poolBytes q :=
  not_inRange_of_apart (h.poolPre hT).workers (h.pool_nw hT) (PoolAt.array (h.poolPre hT).pool).2 hq

omit [Kraken.Labels] in
/-- A `Pool` word at offsets that the window does not write. -/
theorem win_pool (hnw : NoWrap F.p poolBytes) (hret : ∀ q, InRange F.p poolBytes q → ¬ InRange (F.R - 8#64) 8 q) {i : Nat} (hi : i < poolBytes)
    (h8 : 8 ≤ i) (he : i < 256 ∨ 264 ≤ i) : ¬ F.WinW (F.p + BitVec.ofNat 64 i) := by
  have e : (F.p + BitVec.ofNat 64 i).toNat = F.p.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  have e2 : (F.p + BitVec.ofNat 64 256).toNat = F.p.toNat + 256 := toNat_add_ofNat _ _ (by unfold NoWrap poolBytes at hnw; omega)
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  rintro (hq | hq | hq)
  · exact hret _ (inRange_ofLt (by unfold poolBytes; omega)) hq
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e2] at hq
    omega

/-! ## The published job -/

/-- **From the publication to the opening.** -/
theorem Pub.of_lock (h : F.FinPre rt) (hT : 2 ≤ F.T) {st1 st2 : MachineData} {st0 : MachineData} (h0 : st0.dmem = F.d)
    (hH : HeadOut F.R F.it F.base F.L F.T st0 st1) (hL : LockOut F.R F.p F.nT st1.dmem st2) (N1 : F.Near st1.dmem) : F.Pub sb st2.dmem := by
  have hP := h.sitePlace hT
  have hnw := h.pool_nw hT
  have hpool : ∀ q, stk F.R F.S q → ¬ InRange F.p poolBytes q := fun q hq hin ↦ (hP.pool q hin).1 hq
  have hstill : ∀ i < poolBytes, st1.dmem.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := hP.pool _ (inRange_ofLt hi)
    have hc := h.pool_clean hT ⟨hT, .inl (inRange_ofLt hi)⟩
    refine (hH.out _ (fun hin ↦ hq.1 (h.stack.frame.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin)) hc.2.2.2).trans (by rw [h0])
  -- A frame byte off the head's window and the lock's word.
  have hfr : ∀ o < 2448, (o < 80 ∨ 88 ≤ o) → st2.dmem.get? (F.R + BitVec.ofNat 64 o) = st1.dmem.get? (F.R + BitVec.ofNat 64 o) := fun o ho hd ↦ by
    obtain ⟨e, hs⟩ := h.frame_byte ho
    refine hL.same _ (fun hq ↦ hq.elim (fun hq ↦ ?_) (hpool _ hs))
    have hhi := h.stack.frame.hi
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by decide)]; omega), h.stack.frame.off_toNat (by decide), e] at hq
    omega
  have hit : ∀ o < 2448, ¬ InRange F.it 1 (F.R + BitVec.ofNat 64 o) := fun o ho hin ↦ h.it_stk (BarFix.one hin ▸ (h.frame_byte ho).2)
  refine ⟨N1.trans hL.kept fun q hq ↦ hL.same q fun hq' ↦ hq (hq'.elim (fun hq' ↦ .inl (h.stack.frame.win_stk (by decide) (by decide) hq'))
      fun hq' ↦ .inr (.inr ⟨hT, hq'⟩)), env_keep (hH.env _) fun q hq ↦ ?_, fun o ho i hi ↦ ?_,
    fun i hi hp ↦ (hL.pool i hi (.inl hp)).trans (hstill i hi), hL.data, hL.vt, hL.tasks, hL.counter, hL.exited, hL.lock, hL.lockAddr⟩
  · have ha := h.env_above hq
    have e : q = F.R + BitVec.ofNat 64 (q.toNat - F.R.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [h.stack.frame.off_toNat (by omega)]
      omega
    rw [e]
    exact hfr _ (by omega) (by omega)
  · have hc : o + i < 2448 ∧ (o + i < 80 ∨ 88 ≤ o + i) ∧ ((o + i < 448 ∨ 1048 ≤ o + i) ∨ (984 ≤ o + i ∧ o + i < 1000)) := by
      simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
    refine (hfr _ hc.1 hc.2.1).trans ?_
    have hhi := h.stack.frame.hi
    have e := h.stack.frame.off_toNat hc.1
    have e1 := h.stack.frame.off_toNat (o := 448) (by decide)
    have e2 := h.stack.frame.off_toNat (o := 984) (by decide)
    rw [← h0]
    rcases hc.2.2 with hc' | hc'
    · refine hH.out _ (fun hin ↦ ?_) (hit _ hc.1)
      have hin : InRange (F.R + BitVec.ofNat 64 448) 600 (F.R + BitVec.ofNat 64 (o + i)) := hin
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e1] at hin
      omega
    · refine hH.rm _ ?_
      show InRange (F.R + BitVec.ofNat 64 984) 16 _
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e, e2]
      omega

/-- **From the opening to `drain`'s call.** -/
theorem Pub.window (P : F.Pub sb d) (h : F.FinPre rt) (hT : 2 ≤ F.T) (hk : Kept d d') (hs : SameOutside d d' F.WinW) : F.Pub sb d' := by
  have hP := h.sitePlace hT
  have hnw := h.pool_nw hT
  have hF := h.stack.frame
  have hhi := hF.hi
  have hlo := hF.lo
  have hret : ∀ q, InRange (F.R - 8#64) 8 q → stk F.R F.S q := fun q hq ↦ hF.stk_of_frame (by unfold InRange at hq ⊢; omega)
  have hpr : ∀ q, InRange F.p poolBytes q → ¬ InRange (F.R - 8#64) 8 q := fun q hq hr ↦ (hP.pool q hq).1 (hret q hr)
  have hwp : ∀ q, F.WinW q → InRange (F.R - 8#64) 8 q ∨ InRange F.p poolBytes q := fun q hq ↦ hq.imp_right fun hq ↦ by
    rcases hq with hq | hq
    · unfold InRange poolBytes at *; omega
    · exact BarFix.sub hq (show 256 + 8 ≤ poolBytes by decide) (by decide)
  have hfr : ∀ o < 2448, d'.get? (F.R + BitVec.ofNat 64 o) = d.get? (F.R + BitVec.ofNat 64 o) := fun o ho ↦ by
    obtain ⟨e, hst⟩ := h.frame_byte ho
    refine hs _ fun hq ↦ (hwp _ hq).elim (fun hq ↦ ?_) fun hq ↦ (hP.pool _ hq).1 hst
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.fb]; omega), hF.fb, e] at hq
    omega
  have hpw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ poolBytes ∧ (o + n ≤ 256 ∨ 264 ≤ o) → WordAt d (F.p + BitVec.ofNat 64 o) n v →
      WordAt d' (F.p + BitVec.ofNat 64 o) n v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hs _ (win_pool hnw hpr (by omega) (by omega) (by omega))
  refine ⟨P.near.trans hk fun q hq ↦ hs q fun hw ↦ hq ((hwp q hw).elim (fun hw ↦ .inl (hret q hw)) fun hw ↦ .inr (.inr ⟨hT, hw⟩)),
    env_keep P.env fun q hq ↦ ?_, P.words.trans fun o ho i hi ↦ hfr _ ?_, fun i hi hp ↦ (hs _ (win_pool hnw hpr hi ?_ ?_)).trans (P.pool i hi hp),
    hpw (by decide) P.data, hpw (by decide) P.vt, hpw (by decide) P.tasks, hpw (by decide) P.counter, hpw (by decide) P.exited, hpw (by decide) P.lock,
    P.lockAddr.of_agree fun i hi ↦ ?_⟩
  · have ha := h.env_above hq
    have e : q = F.R + BitVec.ofNat 64 (q.toNat - F.R.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [hF.off_toNat (by omega)]
      omega
    rw [e]
    exact hfr _ (by omega)
  · simp only [finOs, List.mem_cons, List.not_mem_nil, or_false] at ho
    omega
  · unfold PubOff at hp; omega
  · unfold PubOff at hp; omega
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hfr _ (by omega)

/-- The workers' array is `L567`'s. -/
theorem Pub.arr (P : F.Pub sb d) (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : InRange F.wp (workerBytes * F.T) q) : d.get? q = F.d.get? q := by
  have hc := h.pool_clean hT ⟨hT, .inr (.inl hq)⟩
  exact P.near.same q fun hn ↦ hn.elim hc.2.2.1 fun hn ↦ hn.elim hc.2.2.2 fun hn ↦ h.arr_not_pool hT hq hn.2

/-- **From `L567` to the published job**: the pass gave the runtime nothing, and no worker's thread started. -/
theorem Pub.since (P : F.Pub sb d) (h : F.FinPre rt) (hT : 2 ≤ F.T) : CallSince F.T F.p F.wp [] F.σ F.lines F.d F.σ F.lines d := by
  refine .write P.near.kept (PoolAt.array (h.poolPre hT).pool).2 fun q hq ↦ hq.elim (fun hq ↦ ?_) (P.arr h hT)
  have e : q = F.p + BitVec.ofNat 64 (poolWorkers + (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat) := by
    rw [← ProverAsm.Runtime.add_ofNat_add_ofNat, BarFix.at_off]
  have hlt : (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
  rw [e]
  generalize (q - (F.p + BitVec.ofNat 64 poolWorkers)).toNat = j at hlt ⊢
  exact P.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)

/-- **`drain`'s precondition**, at its call. -/
theorem Pub.drainPre (P : F.Pub sb d) (h : F.FinPre rt) (hx : F.FixPre sb) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d)
    (hrsp : rspOf m = F.R - 8#64) (hrdi : reg m .rdi = F.p) (hdf : m.df = false) : DrainPre F.Sd F.T (F.fixJob sb) F.cell 0 0 m := by
  subst hd
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  have hal := h.stack.align
  refine ⟨⟨by rw [hrsp, hF.fb]; omega, by rw [hrsp, hF.fb]; omega, fun i hi ↦ ?_⟩, by rw [hrsp, hF.fb]; omega, P.near.topo h, by rw [hrdi]; exact h.pool_nw hT,
    by rw [hrdi]; exact P.counter, ?_, ?_, by omega, hdf⟩
  · exact P.near.kept _ (h.stk_off (h.drain_stk hrsp (inRange_add (by omega) hi))).1
  · rw [hrdi]
    refine ⟨fun h0 ↦ ?_, P.data, P.vt, P.tasks, P.near.word (fun i hi ↦ (hx.vtOff _ (inRange_ofLt hi)).1) hx.vt, hx.vtNw⟩
    have h0 : F.R + BitVec.ofNat 64 704 = 0 := h0
    have := congrArg BitVec.toNat h0
    rw [hF.off_toNat (by decide)] at this
    simp at this
  · have hc := h.pool.pub.cellW
    exact P.near.word (fun i hi ↦ h.stat_still (.inr (inRange_ofLt hi))) hc

/-- The site's place on the stack of the call that the pool's precondition is stated for. -/
theorem Pub.siteOn (P : F.Pub sb d) (h : F.FinPre rt) (hx : F.FixPre sb) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d) (hrsp : rspOf m = F.R - 8#64)
    (hrdi : reg m .rdi = F.p) (hdf : m.df = false) {slot : BitVec 64 → Prop} (hs : ∀ q, ¬ slot q) :
    SiteOn F.m0 m F.S0 F.Sd F.p slot (fun _ ↦ False) :=
  ⟨hrdi, (P.drainPre h hx hT hd hrsp hrdi hdf).1, fun q hq ↦ h.stack.low q (h.drain_stk hrsp hq), fun q hq ↦ hq.elim (fun hq ↦ absurd hq (hs q)) False.elim⟩

/-- A byte of the job is none that the pool's code uses. -/
theorem FixPre.job_free (hx : F.FixPre sb) (h : F.FinPre rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : (F.fixF sb).J F.fx q) :
    ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := by
  rcases fixF_J hq with hq | hq
  · exact fun hp ↦ ((h.pool.entry .xor).shared.2.2.2.1 q hp).1 (h.stack.low q (h.env_stk hq))
  · exact hx.pool hT q hq

/-- A byte of the job is data memory at `L567`, and none of the runtime's or a scratch's. -/
theorem FixPre.job_off (hx : F.FixPre sb) (h : F.FinPre rt) {q : BitVec 64} (hq : (F.fixF sb).J F.fx q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q := by
  rcases fixF_J hq with hq | hq
  · exact h.stk_off (h.env_stk hq)
  · exact ⟨(hx.still q hq).m, (hx.still q hq).off⟩

/-- **The job's bytes at the dispatch.** -/
theorem Pub.jobOk (P : F.Pub sb d) (h : F.FinPre rt) (hx : F.FixPre sb) (hT : 2 ≤ F.T) {m : MachineData} (hd : m.dmem = d) (hrsp : rspOf m = F.R - 8#64)
    (hrdi : reg m .rdi = F.p) {slot : BitVec 64 → Prop} (hs : ∀ q, ¬ slot q) (stop : MachineState → Prop)
    (stk' : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt F.Sd F.T F.tbs F.off (F.fixJob sb) F.cell F.σ F.lines 0 m slot (fun _ ↦ False) stop stk' mem) ((F.fixF sb).J F.fx)
      (fun _ ↦ (F.fixF sb).Reads) (fixupsW F.fx (F.fixF sb).w (F.fixF sb).L) := by
  have E := hx.entry h
  have L : CallSince F.T F.p F.wp [] F.σ F.lines F.d F.σ F.lines m.dmem := hd ▸ P.since h hT
  refine ⟨fun q hq ↦ by rw [hd]; exact P.near.kept q (hx.job_off h hq).1, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (.inl hq), fun c q hc hq ↦ ?_⟩
  · have ho := (hx.job_off h hq).2
    obtain ⟨h1, h2⟩ := free_byte (sc := F.sc) (job := F.fixJob sb) (S' := F.Sd) (c0 := 0) (stk := stk') (mem := mem) (slot := slot) (stop := stop)
      (priv := fun _ ↦ False) hT E L hrdi (hx.job_free h hT hq) ho.2.1 id
    refine ⟨fun hs ↦ ?_, h2, h1, ho⟩
    have hsr := BarFix.toRet hs
    rcases fixF_J hq with hq | hq
    · have := h.drain_below hrsp hsr
      have := h.env_above hq
      omega
    · exact (hx.still q hq).stk (h.drain_stk hrsp hsr)
  · obtain ⟨t, -, -, -, e, -, -, he, hr⟩ := hq
    have hw : F.FixWrites q := ⟨e, he, hr⟩
    have hq : (F.fixF sb).J F.fx q := .inr hw
    have hstill := hx.still q (.inr hw)
    refine ⟨hq, free_write (rt := rt) (S' := F.Sd) (σ := F.σ) (sc := F.sc) (md := m) (job := F.fixJob sb) (lines := F.lines) (c0 := 0) (stk := stk')
      (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := stop) (hx.job_free h hT hq) hstill.off.2.1
      (fun hv ↦ (hx.vtOff q hv).2.1 (.inl hw)) (fun hr ↦ hstill.stk (h.drain_stk hrsp (BarFix.ret ?_ hr).1)) (hs q)
      fun hro ↦ h.pool.roPass hT q hro (.inl hw)⟩
    have hF := h.stack.frame
    have hlo := hF.lo
    have hhi := hF.hi
    have h1 := h.stack.sd
    have h2 := h.stack.sap
    exact ⟨by rw [hrsp, hF.fb]; omega, by rw [hrsp, hF.fb]; omega, fun i hi ↦ by
      rw [hd]
      exact P.near.kept _ (h.stk_off (h.drain_stk hrsp (inRange_add (by omega) hi))).1⟩

end

/-! ## The dispatch -/

public section

variable [Host] {k kt : Nat} {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop}

/-- **The first pass's dispatch**, from the store that opens it to the end of the site's wait, under the pool's one contract: a claim stopped, or the wait
is over, RSP, RBP and R13 are as at the opening, and memory is as `DrainEnd` and `Woken` say of a sequential view `m` of `drain`'s call. -/
theorem fix_pool (hp : NativeRustcX64.Placed code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd) (h : F.FinPre rt) (hx : F.FixPre sb) (hT : 2 ≤ F.T)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3763)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hrbp : reg st.data .rbp = F.p)
    (hr13 : reg st.data .r13 = 0#64) (P0 : F.Pub sb st.data.dmem)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 v) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 3793) ∧ reg st'.data .rsp = F.R ∧ reg st'.data .rbp = F.p ∧
      reg st'.data .r13 = 0#64 ∧ st'.data.df = false ∧ ∃ m : MachineData, F.Pub sb m.dmem ∧ rspOf m = F.R - 8#64 ∧ reg m .rdi = F.p ∧
        (∃ j, Waited F.p j st'.data.dmem) ∧ Woken F.T F.wp F.σ.thr m.dmem st'.data.dmem ∧
        ∃ σ' lines', DrainEnd F.Sd F.T (F.fixJob sb) 0 (regionsEff (fixupsTask F.fx (F.fixF sb).w (F.fixF sb).L) (Fixups.nTasks (F.fixF sb)))
          (LateFree F.σ F.wp F.T F.tbs) rt F.σ F.tbs F.off F.lines m { m with dmem := st'.data.dmem } σ' lines')) st := by
  have hpp := h.poolPre hT
  have hpz := hpp.pool
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  have hpnw := h.pool_nw hT
  have hanw := (PoolAt.array hpz).2
  -- The sequential view of `drain`'s call.
  let KO := F.openCtx st.data
  set m := KO.view openFin (Host.addrOf (k + 3776)) st.data with hm
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) st.data.regs
  have hrspm : rspOf m = F.R - 8#64 := hvr.2.1
  have hrdi : reg m .rdi = F.p := hvr.1
  have hret1 : retOf m = Host.addrOf (k + 3776) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hrbpm : reg m .rbp = F.p := hmr .rbp (.var 1) (by simp [Open.callee]) open_regs.1
  have hr13m : reg m .r13 = 0#64 := (hmr .r13 (.var 33) (by simp [Open.callee]) open_regs.2).trans
    ((Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 13) (by decide)).trans hr13)
  have hdfm : m.df = false := by
    rw [hm, Open.view_df]
    exact hdf
  have hP1 : F.Pub sb m.dmem := P0.window h hT (fun q hq ↦ Open.view_kept hq) fun q hq ↦ Open.viewMem_off fun hs ↦ by
    rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
    · exact absurd ho List.not_mem_nil
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · exact hq (.inl hs)
  clear_value m
  have hDP := hP1.drainPre h hx hT rfl hrspm hrdi hdfm
  have E := hx.entry h
  have hL := hP1.since h hT
  have hL0 := P0.since h hT
  let K := waitCtx F.p m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hSO : SiteOn F.m0 m F.S0 F.Sd F.p K.Slot (fun _ ↦ False) := hP1.siteOn h hx hT rfl hrspm hrdi hdfm hKS
  have hloc : ∀ q, scratchRet m (F.Sd + drainFrame) q → OffRt F.σ F.T F.tbs F.off F.lines q := fun q hq ↦ (h.stk_off (h.drain_stk hrspm hq)).2
  have hword : ∀ {o v : Nat} {d : DataMem}, F.Pub sb d → 560 ≤ o ∧ o + 8 ≤ poolBytes → WordAt F.d (F.p + BitVec.ofNat 64 o) 8 v →
      WordAt d (F.p + BitVec.ofNat 64 o) 8 v := fun P ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact P.pool _ (by omega) (by unfold PubOff; omega)
  have hwp := (PoolAt.workers hpz).1
  have hwl := (PoolAt.workers hpz).2
  have hthere : PoolThere F.Sd F.T F.tbs F.off F.cell F.σ F.lines (F.fixJob sb) F.wp m :=
    poolThere_of_since (sc := F.sc) hT E hL hSO (fun q hq ↦ (hx.vtOff q hq).1.pool hT) (fun _ hb _ _ ↦ hb) (hword hP1 (by decide) hwp)
      (hword hP1 (by decide) hwl) fun q hq ↦ hP1.near.still (h.ro_still hT hq)
  -- The site at the opening.
  have hrt0 := P0.near.rtAt h
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hrt0 hthere hrdi hrspm rfl rfl hpp.workers (fun q hq ↦ (hloc q hq).2.1)
    (by show F.Sd + drainFrame + 8 ≤ F.R.toNat; omega) (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil)
    fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 : WordAt m.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hTb : 24 * F.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hMem : Open.Mem KO st.data.dmem := Open.mem_of hrt0 (since_facts (sc := F.sc) hT E hL0 (fun _ hb _ _ ↦ hb)).live rfl hTb
    (hword P0 (by decide) hwp) (hword P0 (by decide) hwl) (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
      have hq : InRange (F.R - 8#64 - BitVec.ofNat 64 (F.Sd + drainFrame)) (F.Sd + drainFrame + 8) q := hq
      refine P0.near.kept q (h.stk_off (h.drain_stk hrspm ?_)).1
      unfold scratchRet
      rw [hrspm]
      exact hq
  have hgen : Open.Bytes st.data.dmem F.p 8 KO.g0 := by
    have hw : WordAt st.data.dmem F.p 8 (wordOf st.data.dmem F.p 8) :=
      ⟨fun i hi ↦ P0.near.kept _ ((PoolAt.bytes hpz).1 i (by unfold poolBytes; omega)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .rbp [] openCert) st.data :=
    Open.sat_open (K := KO) (pR := .rbp) (ps := []) hMem hrsp hrbp rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) hdf
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 3776)) st.data) openFin code k openHead 60 r st'
  have hopen : QuietOpen Host.exe rt F.Sd F.T F.wp F.σ K.Slot (fun _ ↦ False) st m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 3776)) st.data) openFin code k openHead 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk open_check open_fixed hpc hSat rfl rfl (by omega) hpp.align (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) hshut
  have hKok : K.Ok := ⟨hrbpm, show Reg64.rbp ≠ .rsp from nofun, by
    show F.p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpnw
    unfold poolExited
    omega, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  have hroom : CounterRoom F.T (F.fixJob sb).tasks 0 := by
    have h3 : (F.fixJob sb).tasks ≤ F.L := Fixups.nTasks_le (F.fixF sb)
    have h4 := h.stack.L55
    have h5 := h.T59
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total F.T ((F.fixJob sb).tasks / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt F.Sd F.T F.tbs F.off (F.fixJob sb) F.cell F.σ F.lines F.wp st m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + 3793)) JO (Quiet.Inv K (k + 3776) waitTable) AtStop := {
    pre := hDP
    cellEq := E.ready.1.2.2.2.2.1
    rtAt := hP1.near.rtAt h
    tls := hP1.near.tls h
    cells := E.ready.2.1
    loc := hloc
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hP1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine fix_quiet hp ?_ hKok hret1
      have hal : (reg (KO.view openFin (Host.addrOf (k + 3776)) st.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view openFin (Host.addrOf (k + 3776)) st.data) .rdi = F.p from hvr.1]
        exact hpp.align
      rw [hm]
      exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 3776)) st.data) hal hvr.1 hvr.2.1
    stops := atStop_ok
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun _ _ ↦ barFix_of_since (sc := F.sc) hT E hL hSO }
  have hcellR : ∀ i < 8, ¬ (F.fixF sb).Reads (F.cell + BitVec.ofNat 64 i) := fun i hi hr ↦
    hx.job_free h hT (.inl hr) (.inl (.inr (.inr (.inr (.inl (inRange_ofLt hi))))))
  refine (Fixups.fixups_dispatch hpT hd h208 (stop := AtStop) (fun _ h ↦ h) hDA (hP1.near.inv h hx hP1.env) (hx.fixApart h.cell_fix) hcellR
    fun stk' mem ↦ hP1.jobOk h hx hT rfl hrspm hrdi hKS AtStop stk' mem).mono fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hpc3, hI3, hwait, hend, hwoken⟩
  · exact .inl hstop
  obtain ⟨hrsp3, hrbp3, hr133, hdf3⟩ := fix_out hp hI3 hpc3
  rw [hrdi] at hwait
  exact .inr ⟨hpc3, by show rspOf st3.data = _; rw [hrsp3, hrspm, BitVec.sub_add_cancel], hrbp3.trans hrbpm, hr133.trans hr13m, hdf3, m, hP1, hrspm, hrdi,
    hwait, hwoken, hend⟩

#guard_axioms fix_pool

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
