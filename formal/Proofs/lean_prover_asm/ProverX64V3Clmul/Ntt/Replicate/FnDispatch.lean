module

public import ProverX64V3Clmul.Ntt.Replicate.FnDrain
import ProverAsm.Heavy

/-!
# `replicate`'s pool path: from the opening of the dispatch to the end of its wait (x86-64)

`pool_dispatch`: from the store that opens the dispatch (95, `AtOpen`) to the locks' release (127, `AtWait`), under the
pool's one contract
(`TaskDrains`): the window to `drain`'s call by its check (`open_check`), the job's claims by `repl_dispatch`, the
wait by
`repl_quiet`. There the window's bytes are the tasks', the `Pool`'s words are as the lock left them, and the run's
invariant holds with the runtime at `drain`'s `σ'` (`RInv.drain`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads replStack)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of)

@[expose] public section

/-- `replicate` at the opening `o`, for the check of the window (`FnOpen`). -/
def openCtx [Kraken.Labels] (X : RX) (Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := X.pool
  wp := X.wp
  F := X.fb + 8#64
  T := X.T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem X.pool 8)
  thr := thr
  C := openCert
  m := o

/-- **At the locks' release** (127), after the wait: RSP `fb + 8`, R14 the `Pool`, RBX the dispatch lock, RBP `0`; the
run's invariant
with the runtime at `σ'` and the scratches holding `lc`; the frame, `IN_TASK`'s address at `fb + 24`; the window's bytes
the tasks'; the `Pool`'s words from `392` on those of a taken lock, `Pool::entry` closed. -/
structure AtWait [Host] (k : Nat) (rt : Runtime) (X : RX) (σ' : RtState) (lc : Nat → BitVec 64 × Nat)
    (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 127)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.pool
  rbx : reg st.data .rbx = X.pool + BitVec.ofNat 64 536
  rbp : reg st.data .rbp = BitVec.ofNat 64 0
  inv : RInv rt X σ' lc st.data.dmem
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  win : ∀ q, InRange X.w X.winB q →
    st.data.dmem.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q
  closed : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 v
  lock : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 536) 4 1
  poison : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 540) 1 0
  panicFutex : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 544) 4 0
  panicPoison : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 548) 1 0
  payload : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 552) 8 0
  workers : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolWorkers) 8 X.wp.toNat
  len : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolWorkersLen) 8 X.T

end

public section

variable [Host] {k kt : Nat} {rt : Runtime} {X : RX}

/-- `drain`'s precondition at its call from the frame's base with RDI the `Pool`. -/
theorem Pub.drainPre (h : X.Pre rt) (hT : 2 ≤ X.T) {σ1 : RtState} {m : MachineData} (hP : Pub rt X σ1 m.dmem) {Sd : Nat}
    (hSd : Sd + drainFrame + 176 ≤ X.S) (hrsp : rspOf m = X.fb) (hrdi : reg m .rdi = X.pool) (hdf : m.df = false) :
    DrainPre Sd X.T (replJob X.env X.cap) X.cell 0 0 m := by
  obtain ⟨hfb, h1, h2, -, hFnw⟩ := h.geo (by omega)
  unfold NoWrap at hFnw
  have hS1 := h.stackOk.1
  have hfix : ∀ {a : BitVec 64} {n v : Nat}, WordAt X.m0.dmem a n v →
      (∀ i < n, PoolFixed X.T X.wp X.cell (a + BitVec.ofNat 64 i)) → WordAt m.dmem a n v :=
    fun hw hr ↦ hw.of_agree fun i hi ↦ hP.inv.fixed h (hr i hi)
  have hvt0 := h.vt (replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "") List.mem_cons_self
  have hlab : (transformVtables.lookup replicateVtableLabel).getD "" = Replicate.replLabel := by decide
  rw [hlab] at hvt0
  -- The vtable's slot is none that the run may change.
  have hvtC : ∀ q, InRange (addrOf replicateVtableLabel + BitVec.ofNat 64 vtableCall) 8 q → ¬ X.Chg q := fun q hq ↦ by
    obtain ⟨n1, n2, n3, n4, n5⟩ := h.sh.vt q hq
    have hm := mapped_at hvt0.1.1 hq
    rintro ((hx | hx | hx | ⟨-, hx⟩) | hx | ⟨-, hx⟩)
    · exact n2 (Trace.scratchRet_of_scratch hx)
    · exact n4 hx
    · exact n3 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hx⟩
    · exact n5 (.inl (.inl ⟨hT, .inl hx⟩))
    · exact RX.Pre.not_rt n1 hm (fun s hs hqs ↦ n3 ⟨s, List.mem_append_left _ hs, hqs⟩) hx
    · exact n5 (RX.Pre.late_pb hT hx)
  refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦
      hP.inv.stk h (Trace.scratchRet_of_scratch (h.callee_scratch hSd hrsp (inRange_add_lt hi)))⟩,
    by rw [hrsp]; have := h.rsp16; omega, ?_, by
      rw [hrdi]; exact (ProverX64V3Clmul.Runtime.PoolAt.bytes (h.poolAt hT)).2,
    by rw [hrdi]; exact hP.counter, ?_, hfix h.ready.1.2.2.1 fun i hi ↦ .inl (.inr (.inr (inRange_add_lt hi))),
    by omega, hdf⟩
  · exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.ready.1.1 fun i hi ↦
      hP.inv.fixed h (.inl (.inl (inRange_add_lt hi)))
  · rw [hrdi]
    refine ⟨fun he' ↦ ?_, hP.data, hP.vt, hP.tasks, hvt0.1.of_agree fun i hi ↦
      hP.inv.same _ (hvtC _ (inRange_add_lt hi)), hvt0.2⟩
    have h48 : (X.fb + BitVec.ofNat 64 48).toNat = X.fb.toNat + 48 := toNat_add (by omega)
    have := congrArg BitVec.toNat he'
    change (X.fb + BitVec.ofNat 64 48).toNat = (0 : BitVec 64).toNat at this
    rw [h48] at this
    simp at this

/-- **From the entry to the published job.** -/
theorem Pub.callSince (h : X.Pre rt) (hT : 2 ≤ X.T) {σ1 : RtState} {d : DataMem} (hP : Pub rt X σ1 d) :
    CallSince X.T X.pool X.wp [] X.σ X.sc.lines X.m0.dmem σ1 X.sc.lines d :=
  hP.inv.since h hT fun i hi ↦ by
    rw [add_off]
    exact hP.pool _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)

/-- A word of the `Pool` that the publication leaves alone. -/
theorem Pub.word {σ1 : RtState} {d : DataMem} (hP : Pub rt X σ1 d) {o n v : Nat} (ho : 540 ≤ o ∧ o + n ≤ poolBytes)
    (hw : WordAt X.m0.dmem (X.pool + BitVec.ofNat 64 o) n v) : WordAt d (X.pool + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [add_off]
    exact hP.pool _ (by omega) (by unfold PubOff; omega)

/-- **The dispatch**: from the store that opens it (95) to the end of the site's wait (127). -/
theorem pool_dispatch (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kt)
    (h : X.Pre rt) (hT : 2 ≤ X.T) (hN : 2 ≤ ntask X.cap) {Smc : Nat}
    (hd : TaskDrains rt (replStack Smc) X.cell X.sc.off) (hbud : rt.budget ≤ Smc)
    (hSd : replStack Smc + drainFrame + 176 ≤ X.S) {σ1 : RtState} {st0 : MachineState} (h0 : AtOpen k rt X σ1 st0) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ' lc, AtWait k rt X σ' lc st) st0 := by
  have hS : 176 ≤ X.S := by omega
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  have PP := h.poolPre hT
  have hpa0 := h.poolAt hT
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa0).2
  have hanw := (ProverX64V3Clmul.Runtime.PoolAt.array hpa0).2
  have hR : 0 < X.R := R_pos (t := 0) (by omega)
  have hS1 := h.stackOk.1
  have hP0 := h0.mem
  set Sd := replStack Smc with hSd_def
  have hbudS : rt.budget ≤ Sd := Nat.le_trans hbud (Nat.le_add_left _ _)
  set d := st0.data.dmem with hd0
  -- The sequential view of `drain`'s call.
  let KO := openCtx X Sd σ1.thr st0.data
  set m := KO.view openFin (Host.addrOf (k + 109)) st0.data with hm
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) st0.data.regs
  have hF8 : X.fb + 8#64 - 8#64 = X.fb := BitVec.add_sub_cancel _ _
  have hrspm : rspOf m = X.fb := hvr.2.1.trans hF8
  have hrdi : reg m .rdi = X.pool := hvr.1
  have hret1 : retOf m = Host.addrOf (k + 109) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v →
      reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hr14m : reg m .r14 = X.pool := hmr .r14 (.var 1) (by simp [Open.callee]) open_pool
  have hr12m : reg m .r12 = BitVec.ofNat 64 (2 ^ 63) :=
    hmr .r12 (.lit 9223372036854775808) (by simp [Open.callee]) open_bit
  have hrbxm : reg m .rbx = X.pool + BitVec.ofNat 64 536 :=
    (hmr .rbx _ (by simp [Open.callee]) open_rbx).trans (Trace.add_apply _ _)
  have hrbpm : reg m .rbp = BitVec.ofNat 64 0 := by
    refine (hmr .rbp _ (by simp [Open.callee]) open_rbp).trans (Eq.trans ?_ h0.rbp)
    exact Open.v_reg (K := KO) (t := 0) (w := 1#64) (i := 7) (by decide)
  have hk1 : Kept d m.dmem := fun q hq ↦ Open.view_kept hq
  have hs01 : SameOutside d m.dmem fun q ↦
      InRange X.fb 8 q ∨ InRange X.pool 8 q ∨ InRange (X.pool + BitVec.ofNat 64 256) 8 q :=
    fun q hq ↦ Open.viewMem_off fun hs ↦ by
      rcases hs with ⟨o, ho, -⟩ | hs | hs | hs
      · exact absurd ho List.not_mem_nil
      · exact hq (.inr (.inr hs))
      · exact hq (.inr (.inl hs))
      · have hs : InRange (X.fb + 8#64 - 8#64) 8 q := hs
        rw [hF8] at hs
        exact hq (.inl hs)
  have hdfm : m.df = false := by
    rw [hm, Open.view_df]
    exact h0.df
  have hentry : KO.Ok → WordAt m.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 0 := fun hOk ↦ by
    rw [hm]
    exact (Open.view_entry hOk).wordAt (by decide)
  clear_value m
  set M1 := m.dmem with hM1d
  have hP1 : Pub rt X σ1 M1 := hP0.view h hS hT hk1 hs01
  have hDP : DrainPre Sd X.T (replJob X.env X.cap) X.cell 0 0 m := hP1.drainPre h hT hSd hrspm hrdi hdfm
  have hL0 := hP0.callSince h hT
  have hL := hP1.callSince h hT
  have hscD : ∀ {q : BitVec 64}, scratchRet m (Sd + drainFrame) q → scratch X.m0 X.S q := fun hq ↦
    h.callee_scratch hSd hrspm hq
  have hlive : ∀ {d' : DataMem}, Pub rt X σ1 d' → ∀ b ∈ X.σ.live, (∀ i < X.T, b ≠ lineBlock (X.sc.lines i)) →
      b ∉ ([] : List (BitVec 64 × Nat)) → b ∈ σ1.live := fun hP b hb hne _ ↦ hP.inv.live b hb hne
  have hwp := (ProverX64V3Clmul.Runtime.PoolAt.workers hpa0).1
  have hwl := (ProverX64V3Clmul.Runtime.PoolAt.workers hpa0).2
  -- The pool at the dispatch.
  let K := waitCtx X.pool m
  have hKS : ∀ q, ¬ K.Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hSO : SiteOn X.m0 m X.S Sd X.pool K.Slot (fun _ ↦ False) :=
    ⟨hrdi, hDP.1, fun q hq ↦ Trace.scratchRet_of_scratch (hscD hq), fun q hq ↦
      hq.elim (fun hq ↦ absurd hq (hKS q)) False.elim⟩
  have E := h.entryOk
  have hthere : PoolThere Sd X.T X.sc.tbs X.sc.off X.cell σ1 X.sc.lines (replJob X.env X.cap) X.wp m :=
    poolThere_of_since (sc := X.sc) hT E hL hSO (fun q hq ↦
        have hn := (h.sh.vt q hq).2.2.2.2
        ⟨fun hm ↦ hn (.inl (.inl hm)), fun hl ↦ hn (RX.Pre.late_pb hT (.inl hl))⟩)
      (hlive hP1) (hP1.word (by decide) hwp) (hP1.word (by decide) hwl) fun q hq ↦ hP1.inv.same q (h.ro_not_chg hT hq)
  -- The site at the opening.
  have hgs : ∀ q, scratchRet m (Sd + drainFrame) q → GotApart q 1 := fun q hq ↦ (h.wr_byte (.inl (hscD hq))).2.2.1
  have hF9 : (X.fb + 8#64).toNat = X.fb.toNat + 8 := toNat_add (i := 8) (by omega)
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) hP0.inv.rtAt hthere hrdi (hrspm.trans hF8.symm) rfl rfl PP.workers hgs
    (by show Sd + drainFrame + 8 ≤ (X.fb + 8#64).toNat; rw [hF9]; omega) (fun _ ho ↦ absurd ho List.not_mem_nil)
    (fun _ ho ↦ absurd ho List.not_mem_nil) fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 := hentry hKOk
  have hTb : 24 * X.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hMem : Open.Mem KO d := Open.mem_of (K := KO) (htop := fun q hq ↦ hP0.inv.stk h
      (Open.top_stk (F := X.fb + 8#64) (by omega) (by omega) (by omega) (by omega) hq)) hP0.inv.rtAt (since_facts (sc := X.sc) hT E hL0 (hlive hP0)).live rfl hTb
    (hP0.word (by decide) hwp) (hP0.word (by decide) hwl)
    (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
      have hq : InRange (X.fb + 8#64 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
      refine hP0.inv.stk h (Trace.scratchRet_of_scratch (hscD ?_))
      unfold scratchRet
      rw [hrspm, ← hF8]
      exact hq
  have hgen : Open.Bytes d X.pool 8 KO.g0 := by
    have hw : WordAt d X.pool 8 (wordOf d X.pool 8) :=
      ⟨fun i hi ↦ hP0.inv.wr_some h (.inr (.inr (.inr ⟨hT, inRange_add_lt (by unfold poolBytes; omega)⟩))), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r14 [] openCert) st0.data :=
    Open.sat_open (K := KO) (pR := .r14) (ps := []) hMem h0.rsp h0.r14 rfl hgen
      (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) h0.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let JO : MachineState → Prop := fun st' ↦
    ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 109)) st0.data) openFin code k openHead 60 r st'
  have hopen : QuietOpen Host.exe rt Sd X.T X.wp σ1 K.Slot (fun _ ↦ False) st0 m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 109)) st0.data) openFin code k openHead 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk open_check open_fixed h0.pc hSat rfl rfl
      (Nat.le_trans hbudS (Nat.le_add_right _ _)) PP.align (body_align h.rsp16 (by decide)) (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) h0.shut
  have hKok : K.Ok := ⟨hr14m, show Reg64.r14 ≠ .rsp from nofun, by
    show X.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpnw
    unfold poolExited
    omega,
    fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  -- The job.
  have hinv := hP1.replInv h hS hR
  have hroom : CounterRoom X.T (ntask X.cap) 0 := by
    have hn := (ntask_lt h).2
    have hw := h.winNw
    unfold NoWrap RX.winB at hw
    unfold NoWrap workerBytes at hanw
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total X.T (ntask X.cap / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt Sd X.T X.sc.tbs X.sc.off (replJob X.env X.cap) X.cell σ1 X.sc.lines X.wp st0 m K.Slot
      (fun _ ↦ False) (Host.addrOf (k + 127)) JO (Quiet.Inv K (k + 109) waitTable) (fun _ ↦ False) := {
    pre := hDP
    cellEq := h.ready.1.2.2.2.2.1
    rtAt := hP1.inv.rtAt
    tls := hP1.inv.tls
    cells := h.ready.2.1
    loc := fun q hq ↦
      let ⟨a, b, c, e⟩ := h.wr_byte (.inl (hscD hq))
      hP1.inv.offRt b a c e
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hP1.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine repl_quiet hp ?_ hKok hr12m hret1
      have hal : (reg (KO.view openFin (Host.addrOf (k + 109)) st0.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view openFin (Host.addrOf (k + 109)) st0.data) .rdi = X.pool from hvr.1]
        exact PP.align
      rw [hm]
      exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 109)) st0.data) hal hvr.1 hvr.2.1
    stops := ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun _ _ ↦ barFix_of_since (sc := X.sc) hT E hL hSO }
  refine Eventually.bind (repl_dispatch hpT hd hbud hDA (by omega) hinv (fun i hi ↦ h.cell_off hS hi hR)
    fun stk mem ↦ repl_jobOk h hT hR hSd hrspm hP1 hL hSO hKS (fun _ h ↦ h) _ stk mem) fun st3 h3 ↦ ?_
  rcases h3 with hstop | ⟨hpc3, hI3, ⟨_, hwait⟩, ⟨σ', lines', hend⟩, hwoken⟩
  · exact hstop.elim
  obtain ⟨hrsp3, hr14_3, hrbx3, hrbp3, hdf3⟩ := repl_out hp hI3 hpc3
  -- After the wait.
  set M2 := st3.data.dmem with hM2d
  obtain ⟨cs, htiles, hso⟩ := hend.run
  replace hso : SameOutside _ M2 _ := hso
  have hw : X.cap.dst.toNat + X.cap.winBytes ≤ 2 ^ 64 := by rw [h.capWin]; exact h.winNw
  have hTR := taskRegions (c := X.cap) (cell := X.cell) X.B hR hw fun i hi ↦ (h.cell_off hS hi hR).1
  have hpoolC : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q →
      InRange X.pool poolBytes q := fun q hq ↦ by
    rw [hrdi] at hq
    rcases hq with hq | hq | hq
    · exact word_pool (by decide) hq
    · exact word_pool (by decide) hq
    · exact word_pool (by decide) hq
  -- What the dispatch may change besides the window.
  have hchg : ∀ q, (scratch m (Sd + drainFrame) q ∨
      (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q) ∨
          LateFree σ1 X.wp X.T X.sc.tbs q ∨
        (RtMem σ1 X.T X.sc.lines M1 q ∧ ¬ NewLive σ1 σ' X.T X.sc.lines lines' q)) →
      scratch m (Sd + drainFrame) q ∨ (InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts X.pool q) ∨
        LateFree X.σ X.wp X.T X.sc.tbs q ∨ X.Rt q := fun q hq ↦ by
    rw [hrdi] at hq
    exact hq.imp_right (·.imp_right (·.imp (lateFree_congr hP1.inv.threads).1 fun hr ↦ hP1.inv.loose hr.1))
  -- What `drain` keeps.
  have hkD : ∀ q, ¬ scratch m (Sd + drainFrame) q →
      ¬ (InRange (X.pool + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts X.pool q) → ¬ LateFree X.σ X.wp X.T X.sc.tbs q →
      ¬ X.Rt q → ¬ InRange X.w X.winB q → M2.get? q = M1.get? q := fun q e1 e2 e3 e4 e5 ↦ by
    rw [hso q fun hc ↦ (hchg q hc).elim e1 (·.elim e2 (·.elim e3 e4))]
    exact runClaims_get?_of (regions_confined hTR).1 (fun c hc ↦ by
      obtain ⟨t, -, -, ht, hr⟩ := (regionsW_iff c q).mp hc
      exact e5 (by rw [← h.capWin]; exact taskReg_win ht hR hw hr)) cs M1
  have hsame2 : ∀ q, ¬ X.Chg q → M2.get? q = M1.get? q := fun q hq ↦
    hkD q (fun hs ↦ hq (.inl (.inl (hscD (Trace.scratchRet_of_scratch hs)))))
      (fun hc ↦ hq (.inl (.inr (.inr (.inr ⟨hT, hpoolC q (by rw [hrdi]; exact hc)⟩)))))
      (fun hl ↦ hq (.inr (.inr ⟨hT, hl⟩))) (fun hr ↦ hq (.inr (.inl hr))) fun hw' ↦ hq (.inl (.inr (.inr (.inl hw'))))
  have inv2 : RInv rt X σ' lines' M2 :=
    hP1.inv.drain (m := m) (m' := { m with dmem := M2 }) hend.step hend.new hend.saved.2 hend.hole hwoken hsame2
      (hend.ids X.wp hthere.array.1)
  -- A byte of the frame above `fb + 8`.
  have hlt : ∀ q, scratch m (Sd + drainFrame) q → q.toNat < X.fb.toNat + 8 := fun q hs ↦ by
    have hs' := Trace.scratchRet_of_scratch hs
    have hfsd : (X.fb - BitVec.ofNat 64 (Sd + drainFrame)).toNat = X.fb.toNat - (Sd + drainFrame) :=
      toNat_sub_of (by omega)
    unfold scratchRet at hs'
    rw [hrspm, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfsd]; omega), hfsd] at hs'
    omega
  have hkF : ∀ q, InRange X.fb 184 q → X.fb.toNat + 8 ≤ q.toNat → M2.get? q = M1.get? q := fun q hq hle ↦ by
    have hsr := h.fb_scratchRet hS hq
    exact hkD q (fun hs ↦ by have := hlt q hs; omega)
      (fun hc ↦ fb_not_reads h hS hq (.inl ⟨hT, .inl (hpoolC q (by rw [hrdi]; exact hc))⟩))
      (fun hl ↦ (h.preads (RX.Pre.late_pb hT hl)).1 hsr) (h.stk_not_rt hsr)
      fun hw' ↦ (h.region_byte RX.Pre.win_mem hw').1 hsr
  -- The `Pool`'s words but the counts.
  have hkP : ∀ i < poolBytes, 392 ≤ i → M2.get? (X.pool + BitVec.ofNat 64 i) = M1.get? (X.pool + BitVec.ofNat 64 i) :=
    fun i hi h392 ↦ by
      have hin : InRange X.pool poolBytes (X.pool + BitVec.ofNat 64 i) := inRange_add_lt hi
      have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) := .inl ⟨hT, .inl hin⟩
      refine hkD _ (fun hs ↦ (h.reads hr).1 (Trace.scratchRet_of_scratch (hscD (Trace.scratchRet_of_scratch hs)))) ?_ ?_
        (h.reads_not_rt hr) fun hw' ↦ (h.reads hr).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hw'⟩
      · rintro (hc | hc | hc)
        · exact not_word hpnw hi (by decide) (.inr (by unfold poolCounter; omega)) hc
        · exact not_word hpnw hi (by decide) (.inr (by unfold poolEntry; omega)) hc
        · exact not_word hpnw hi (by decide) (.inr (by unfold poolExited; omega)) hc
      · rintro (hl | ⟨j, -, hj, hl⟩)
        · exact (h.ready.2.2.1 hT _ hl).1 hin
        · exact not_inRange_of_apart PP.workers hpnw hanw (RX.Pre.entry_arr hj hl) hin
  have hPW : ∀ {o n v : Nat}, 540 ≤ o ∧ o + n ≤ poolBytes → WordAt X.m0.dmem (X.pool + BitVec.ofNat 64 o) n v →
      WordAt M2 (X.pool + BitVec.ofNat 64 o) n v := fun ho hw ↦ (hP1.word ho hw).of_agree fun i hi ↦ by
    rw [add_off]
    exact hkP _ (by omega) (by omega)
  have hwin2 : ∀ q, InRange X.w X.winB q →
      M2.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q := fun q hq ↦ by
    have hb := h.region_byte RX.Pre.win_mem hq
    have hr0 : InRegions (X.sc.regions X.T ++ X.rs) q := ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩
    rw [hso q fun hc ↦ by
        rcases hchg q hc with hs | hc | hl | hr
        · exact hb.1 (Trace.scratchRet_of_scratch (hscD (Trace.scratchRet_of_scratch hs)))
        · exact (h.reads (.inl ⟨hT, .inl (hpoolC q (by rw [hrdi]; exact hc))⟩)).2.2.2 hr0
        · exact (h.preads (RX.Pre.late_pb hT hl)).2.2.2 hr0
        · exact h.wr_not_rt (.inr (.inr (.inl hq))) hr,
      runClaims_regions (f := task X.cap X.B) (n := ntask X.cap) htiles]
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
      exact hP1.win q hq
  have hwe := hwait.1
  rw [hrdi] at hwe
  refine .done _ ⟨σ', lines', hpc3, by rw [hrsp3, hrspm], hdf3, hr14_3.trans hr14m, hrbx3.trans hrbxm,
      hrbp3.trans hrbpm, inv2,
    hP1.frame.of_agree fun q hq ↦ hkF q (frameBytes_fb hFnw hq) (by have := (frameBytes_toNat hFnw hq).1; omega),
    fun j hj ↦ bytesAt_fb (fun i hi ↦ ?_) hP1.itSlot j hj, hwin2, ⟨_, Nat.le_add_right _ _, hwe⟩, ?_,
    hPW (by decide) (ProverX64V3Clmul.Runtime.PoolAt.poison hpa0), ?_, ?_, ?_, hPW (by decide) hwp, hPW (by decide) hwl⟩
  · have hi8 : i < 8 := by simpa using hi
    exact hkF _ (inRange_add_lt (by omega)) (by rw [toNat_add (by omega)]; omega)
  · exact hP1.lock.of_agree fun i hi ↦ by
      rw [add_off]
      exact hkP _ (by unfold poolDispatchLock poolBytes; omega) (by unfold poolDispatchLock; omega)
  · have := WordAt.zero_sub PP.words.2.1 (o := 0) (m := 4) (by decide)
    rw [BitVec.add_zero] at this
    exact hPW (o := 544) (by decide) this
  · have := WordAt.zero_sub PP.words.2.1 (o := 4) (m := 1) (by decide)
    rw [add_off] at this
    exact hPW (o := 548) (by decide) this
  · exact hPW (o := 552) (by decide) PP.words.2.2.1

end

#guard_axioms Pub.drainPre
#guard_axioms pool_dispatch

end ProverX64V3Clmul.Ntt.ReplicateFn
