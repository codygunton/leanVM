module

public import ProverX64V3Clmul.Pool.FinishCall.Wait
public import ProverX64V3Clmul.Pool.FinishCall.Wake
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.ClaimIn

/-!
# A dispatch of `finish` under the pool's contract (x86-64)

The pool's contract starts at the store that opens `Pool::entry` and ends with the site's wait (`DispatchAt`). It speaks
of the state `m` in which the site would call `drain` if no other thread had run.

- `DispIn`: what a dispatch knows of the memory `d` at which its job is complete: the publication's facts (`PHyp`,
  `PPool`), the scratches, and the pool's bytes since a point `m0` where the pool was ready (`EntryOk`, `CallSince`).
- `CallAt`: the facts of `m`: `drain`'s argument, stack and return address, and its memory next to `d`.
- `dispatchAt`: `DispatchAt` from both, the way from the opening to the call (`QuietOpen`) and the site's wait.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a dispatch knows of the memory `d` at which its job is complete**: the publication's facts, two threads at
least, the workers' scratches; the stack and the pool off the runtime's state; the pool's bytes since the point `m0`,
where the pool was ready (`EntryOk`, on the stack `S0`): what the runtime did since (`CallSince`), its blocks still
live, the bytes that a worker's start reads unchanged. -/
structure DispIn (vt tr : Label) (rt : Runtime) (S Sw Sd : Nat) (R it cell p wp : BitVec 64) (T : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (sc : Scratches) (d : DataMem) (S0 : Nat) (σ0 : RtState)
    (rs : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  hyp : PHyp vt tr rt S Sw Sd R it cell T 0 σ d
  pool : PPool vt S R it cell p wp T σ d
  two : 2 ≤ T
  tls : TlsScratch σ T sc.tbs sc.off lines d
  stkOff : ∀ q, stk R S q → OffRt σ T sc.tbs sc.off lines q
  poolOff : ∀ q, PoolMem p wp T d q → OffRt σ T sc.tbs sc.off lines q
  entry : EntryOk rt S0 σ0 T p wp cell sc rs (vtA vt) m0
  since : CallSince T p wp rs σ0 sc.lines m0.dmem σ lines d
  stack : ∀ q, stk R S q → scratchRet m0 S0 q
  live : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ rs → b ∈ σ.live
  vtOff : ∀ q, InRange (vtA vt + BitVec.ofNat 64 vtableCall) 8 q → ¬ PoolMem p wp T m0.dmem q ∧ ¬ LateMem σ0 T sc.tbs q
  ro : ∀ q, ThreadRo q → d.get? q = m0.dmem.get? q
  budget : rt.budget ≤ Sd + drainFrame

/-- **The state `m` of `drain(p)`'s call**, next to the memory `d` of the complete job: RSP the return slot, the return
address, RBP the pool, R13 the lock's flag `0`; memory kept, changed only in the stack and the `Pool`, there only at the
publication's offsets (`PubOff`); the `Pool` as the join reads it, the job's words and the lock's address in the frame.
-/
structure CallAt (lo : Nat) (vt : Label) (S : Nat) (R p : BitVec 64) (n : Nat) (ret : Int64) (d : DataMem)
    (m : MachineData) : Prop where
  rsp : rspOf m = R - 8#64
  rdi : reg m .rdi = p
  ret : retOf m = ret
  rbp : reg m .rbp = p
  r13 : reg m .r13 = 0#64
  df : m.df = false
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (fun q ↦ stk R S q ∨ InRange p poolBytes q)
  poolKeep : ∀ i < poolBytes, ¬ PubOff i → m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)
  frame : ∀ o < 2448, o < lo ∨ lo + 8 ≤ o → m.dmem.get? (R + BitVec.ofNat 64 o) = d.get? (R + BitVec.ofNat 64 o)
  join : JoinAt p m.dmem
  job : JobWords vt p (R + 704#64) n m.dmem
  lockAddr : WordAt m.dmem (R + BitVec.ofNat 64 lo) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat

/-- The job published at `R + 704` with the vtable `vt` and the trampoline `tr`, `n` tasks. -/
abbrev siteJob (vt tr : Label) (R : BitVec 64) (n : Nat) : Job := ⟨R + 704#64, vtA vt, n, Kraken.label! tr⟩

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {vt tr : Label} {S Sw Sd S0 T n lo : Nat} {R it cell p wp : BitVec 64}
  {σ σ0 : RtState} {lines : Nat → BitVec 64 × Nat} {sc : Scratches} {rs : List (BitVec 64 × Nat)} {d : DataMem}
  {m0 m : MachineData}

/-- `drain`'s stack is the frame's. -/
theorem CallAt.scratch_stk {ret : Int64} (hC : CallAt lo vt S R p n ret d m)
    (hy : PHyp vt tr rt S Sw Sd R it cell T 0 σ d) {q : BitVec 64}
    (hq : scratchRet m (Sd + drainFrame) q) : stk R S q := by
  unfold scratchRet at hq
  rw [hC.rsp] at hq
  exact wakeSt_stk hy.frame hy.sd hq

/-- `drain`'s precondition at the call, the counter at `0` and the dispatcher worker `0`. -/
theorem CallAt.pre {ret : Int64} (hC : CallAt lo vt S R p n ret d m) (hy : PHyp vt tr rt S Sw Sd R it cell T 0 σ d)
    (hpp : PPool vt S R it cell p wp T σ d) (hT : 2 ≤ T) : DrainPre Sd T (siteJob vt tr R n) cell 0 0 m := by
  have hF := hy.frame
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have hal := hy.align
  have hsd := hy.sd
  have hoff : ∀ q, ¬ stk R S q → ¬ PoolMem p wp T d q → m.dmem.get? q = d.get? q := fun q h1 h2 ↦
    hC.same q fun h ↦ h.elim h1 fun h ↦ h2 ⟨hT, .inl h⟩
  refine ⟨⟨by rw [hC.rsp, hfb]; omega, by rw [hC.rsp, hfb]; omega, fun i hi ↦ ?_⟩, by rw [hC.rsp, hfb]; omega,
    TopologyAt.of_agree hy.topo fun i hi ↦ ?_, by rw [hC.rdi]; exact (PoolAt.bytes hpp.pre.pool).2,
    by rw [hC.rdi]; exact hC.job.2.2.2, ?_, hy.cellW.of_agree fun i hi ↦ ?_, by omega, hC.df⟩
  · rw [hC.rsp]
    exact hC.kept _ (hy.lowOk _ (wakeSt_stk hF hsd (inRange_add (by omega) hi))).1
  · have hq : Statics (addrOf topologyLabel + BitVec.ofNat 64 i) := .inl (inRange_add (by decide) hi)
    exact hoff _ (hy.statLow _ hq) fun h ↦ hpp.pre.not_statics h hq
  · rw [hC.rdi]
    refine ⟨fun h0 ↦ ?_, hC.job.1, hC.job.2.1, hC.job.2.2.1,
      hy.vt.of_agree fun i hi ↦ hoff _ (hy.vtOff i hi).1 (hpp.vtPool i hi), hy.vtNw⟩
    have h0 : R + 704#64 = 0#64 := h0
    have h := congrArg BitVec.toNat h0
    rw [hF.off_toNat (o := 704) (by decide)] at h
    simp at h
  · exact hoff _ (hy.cellLow i hi) (hpp.pre.cellApart i hi)

section
variable {ret : Int64}

/-- What the site wrote since its job's memory is off the runtime's state. -/
theorem DispIn.wrote_off (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) {q : BitVec 64}
    (hq : stk R S q ∨ InRange p poolBytes q) : OffRt σ T sc.tbs sc.off lines q :=
  hq.elim (hI.stkOff q) fun hq ↦ hI.poolOff q ⟨hI.two, .inl hq⟩

/-- The workers' array and its address are the job's memory's. -/
theorem CallAt.array (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) {q : BitVec 64}
    (hq : InRange (p + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q) :
    m.dmem.get? q = d.get? q := by
  have hpp := hI.pool
  rcases hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = p + BitVec.ofNat 64 (poolWorkers + j) := by
      refine ⟨_, hq, ?_⟩
      rw [← add_ofNat_add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact hC.poolKeep _ (by unfold poolWorkers poolBytes; omega) (by unfold PubOff poolWorkers; omega)
  · exact hC.same q fun h ↦ h.elim (hpp.lowPool q ⟨hI.two, .inr (.inl hq)⟩)
      (not_inRange_of_apart hpp.pre.workers (PoolAt.bytes hpp.pre.pool).2 (PoolAt.array hpp.pre.pool).2 hq)

/-- The runtime's way from the point `m0` to the call. -/
theorem CallAt.since (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) :
    CallSince T p wp rs σ0 sc.lines m0.dmem σ lines m.dmem :=
  hI.since.trans (CallSince.write hC.kept (PoolAt.array hI.pool.pre.pool).2 fun _ hq ↦ hC.array hI hq)

/-- The call's stack is the point `m0`'s; the site has no slot of its own. -/
theorem CallAt.siteOn (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) :
    SiteOn m0 m S0 Sd p (waitCtx p m).Slot (fun _ ↦ False) :=
  ⟨hC.rdi, (hC.pre hI.hyp hI.pool hI.two).1, fun q hq ↦ hI.stack q (hC.scratch_stk hI.hyp hq),
    fun _ hq ↦ hq.elim (fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) False.elim⟩

/-- The pool is there at the call. -/
theorem CallAt.there (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) :
    PoolThere Sd T sc.tbs sc.off cell σ lines (siteJob vt tr R n) wp m := by
  have hT := hI.two
  have E := hI.entry
  have hpw := PoolAt.workers hI.pool.pre.pool
  have hW : ∀ {a v : Nat}, a + 8 ≤ poolBytes → (∀ j < 8, ¬ PubOff (a + j)) →
      WordAt d (p + BitVec.ofNat 64 a) 8 v → WordAt m.dmem (p + BitVec.ofNat 64 a) 8 v := fun h1 h2 h ↦
    wordAt_pool hC.poolKeep h1 h2 h
  refine poolThere_of_since (job := siteJob vt tr R n) hT E (hC.since hI) (hC.siteOn hI) hI.vtOff hI.live
    (hW (by decide) (fun j hj ↦ by unfold PubOff poolWorkers; omega) hpw.1)
    (hW (by decide) (fun j hj ↦ by unfold PubOff poolWorkersLen; omega) hpw.2) fun q hq ↦ ?_
  refine (hC.same q fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_).trans (hI.ro q hq)
  · exact ((since_facts hT E hI.since hI.live).ro q hq).2.1 (hI.stack q h)
  · exact ((E.ready.2.2.2 hT).2.2 q hq).1 ⟨hT, .inl h⟩

/-- The runtime's state at the call. -/
theorem CallAt.rtAt (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) : RtAt rt σ m.dmem :=
  RtAt.of_same hI.hyp.rt hC.kept hC.same (fun _ hq ↦ (hI.wrote_off hq).1) fun l hl i hi hq ↦
    hq.elim (hI.hyp.got l hl i hi) fun hq ↦ hI.pool.pre.got l hl i hi ⟨hI.two, .inl hq⟩

/-- The workers' scratches at the call. -/
theorem CallAt.tls (hC : CallAt lo vt S R p n ret d m)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0) :
    TlsScratch σ T sc.tbs sc.off lines m.dmem := fun i hi ↦
  have h := hI.tls i hi
  ⟨h.1.of_sameOutside hC.kept hC.same fun _ hj _ hc ↦ (hI.wrote_off hc).2.2 i hi (.inl (inRange_add (by decide) hj)),
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun q hq ↦ ⟨hC.kept q (h.2.2.2.2.2.1 q hq).1, (h.2.2.2.2.2.1 q hq).2⟩, h.2.2.2.2.2.2⟩

/-- The wait's registers and addresses at the call. -/
theorem CallAt.waitOk (hC : CallAt lo vt S R p n ret d m) (hnw : NoWrap p poolBytes) : (waitCtx p m).Ok := by
  refine ⟨hC.rbp, show Reg64.rbp ≠ .rsp from nofun, ?_, fun _ h ↦ absurd h List.not_mem_nil,
    fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  show p.toNat + (poolExited + 8) ≤ 2 ^ 64
  unfold NoWrap poolBytes at hnw
  unfold poolExited
  omega

end

/-- **A dispatch of `finish` meets the pool's contract**: from its job's complete memory (`DispIn`), the state of
`drain`'s call (`CallAt`), the room for the claim counter, and the way from the opening `o` to the call (`hopen`), with
states `J` that keep the callee-saved registers. The site has no slot of its own. -/
theorem dispatchAt (hp : Placed code k) (W : WaitCode)
    (hI : DispIn vt tr rt S Sw Sd R it cell p wp T σ lines sc d S0 σ0 rs m0)
    (hC : CallAt lo vt S R p n (Host.addrOf (k + W.ret)) d m) (hroom : CounterRoom T n 0) {o : MachineState}
    {J stop : MachineState → Prop}
    (hopen : ∃ μ, QuietOpen Host.exe rt Sd T wp σ (waitCtx p m).Slot (fun _ ↦ False) o m J μ)
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hstop : StopsOk stop) :
    DispatchAt rt Sd T sc.tbs sc.off (siteJob vt tr R n) cell σ lines wp o m (waitCtx p m).Slot (fun _ ↦ False)
      (Host.addrOf (k + (W.ret + 17))) J (Quiet.Inv (waitCtx p m) (k + W.ret) (waitTable W.ret)) stop where
  pre := hC.pre hI.hyp hI.pool hI.two
  cellEq := hI.entry.ready.1.2.2.2.2.1
  rtAt := hC.rtAt hI
  tls := hC.tls hI
  cells := hI.entry.ready.2.1
  loc := fun q hq ↦ hI.stkOff q (hC.scratch_stk hI.hyp hq)
  there := hC.there hI
  room := hroom
  entry0 := by rw [hC.rdi]; exact hC.join.entry
  exited0 := by rw [hC.rdi]; exact hC.join.exited
  opened := hopen
  quiet := by
    rw [hC.rdi]
    exact W.quiet hp hJ (hC.waitOk (PoolAt.bytes hI.pool.pre.pool).2) hC.ret
  stops := hstop
  slots := fun _ _ _ hq ↦ hq.elim (fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) False.elim
  pool := fun _ _ ↦ barFix_of_since hI.two hI.entry (hC.since hI) (hC.siteOn hI)

#guard_axioms dispatchAt

end

end

end ProverX64V3Clmul.Pool.FinishCall
