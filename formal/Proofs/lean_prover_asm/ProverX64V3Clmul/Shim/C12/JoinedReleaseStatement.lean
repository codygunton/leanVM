module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.PoolCarry
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C12.13: the wait of a published dispatch and the release of its locks, the statement

`joinedDispatchRelease` lacks one fact. Its end, the pool ready again (`PoolReady`), needs the dispatch's fixed
bytes (`PoolFixed`) as they were before; the release clears `IN_TASK`, and no hypothesis puts `IN_TASK` off
`TOPOLOGY`'s and `POOL`'s statics (`DispatchStatics`). `joinedDispatchReleaseAt` is the form that is proved: that
fact, then `joinedDispatchRelease`.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (JoinAt)
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- C12.13 · From the instruction opening a published dispatch, run the actual
wait before releasing the lock. `m` is the sequential view of the call of `drain`,
not a snapshot of its real return; `before` supplies the prior ready pool. Derive
`QuietWait` from the placed interval `K.back`–`D.un` using `Quiet.quietWait_of`.
The exit table describes registers only, not reachability or completed results.
The runtime bridge is `DrainSpecMachine` (reference revision
35c3eaa964, `Bridge/ProverAsm/Statement/Runtime/Machine.lean`), conditional on its
`TCB-runtime.md` assumptions, including FairWorkers, WaitEnds, StackViews, OneGhost,
LibraryView and late-start behavior. `Safe` for every `Placed` stack view is the
C12.12 worker obligation, for each cause `short` of a refused request as the contract
asks, with its abstract END transferred through `EndMem` and
`Late`. `post` keeps the workers' numbers (`WorkerIdsSet` at `before` gives it at the end), as the end's
`PoolReady` needs them: a claim writes no worker's `WORKER_ID` word, and a worker that starts late sets its own
before its handle's word (`Late.ids`), so the caller's `Safe` carries it through `EndMem` and `Late`.
Release uses the `DispCode.wU/okU` walk underlying `JoinWalk.unlock_step`
and `PoolReady.carry`; it does not require frame bytes unrelated to the release
to keep their values.
`Mle/EvalPar/PoolJoin.lean:pool_path` is a conditional site application, not a census.

`n` counts tasks; this pooled path is taken only for `2 ≤ n` and `2 ≤ T`.
The run determines `j`, the number of background workers that joined. In particular,
`j = 0` is a real wait (close the gate, then observe zero exits); it is not the empty
job, which takes the inline path without opening the gate. Results belong to the
caller, outside runtime-owned bytes in the library view and unchanged by late worker
activity without a new dispatch. The caller must supply `expected` from the job's
semantics, not choose it after the run.

`Stp short` is the set of stops that a claim may reach (`StopsOk`), as the `handle_alloc_error` of a refused allocation with the cause `short`;
it is empty for a job whose claims never stop. A stop of the run is then a `DrainStop`, as in the contract.
-/
def joinedDispatchRelease [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (Stp : Prop → MachineState → Prop) (out : BitVec 64)
    (expected : List UInt8) : Prop :=
  let p := c.X.p
  let wp := c.X.wp
  let T := c.X.T
  let job := K.job c n
  let lock := p + BitVec.ofNat 64 poolDispatchLock
  let w := D.un - K.back
  let f := (code.drop K.back).take (w + 1)
  let ctx : Quiet.Ctx := ⟨p, m, D.pR, offs⟩
  let tb := Quiet.table D.pR offs f w (Quiet.start kn)
  let result := fun (s : RtState) (d : DataMem) ↦
    BytesAt d out expected ∧
      ∀ q, InRange out expected.length q → ¬ s.own q ∧ ¬ LateFree s wp T c.X.tbs q
  let region := fun q ↦ InRange c.base K.fsz q ∨ q = c.X.it ∨ InRange p poolBytes q ∨
    InRange (addrOf globalPanicCountLabel) 8 q
  let post := fun (γ : Ghost) (d : DataMem) ↦
    result γ.rt d ∧ RtAt c.rt γ.rt d ∧ SameThreads σ γ.rt ∧
    (∃ ls, TlsScratch γ.rt T c.X.tbs c.X.off ls d ∧
      ∀ q, q = c.X.it ∨ InRange p poolBytes q → OffRt γ.rt T c.X.tbs c.X.off ls q) ∧
    (∀ q, region q → (m.dmem.get? q).isSome → (d.get? q).isSome) ∧
    (∀ q, (K.itRegs = [] ∧ InRange (c.base + BitVec.ofNat 64 K.itO) 8 q) ∨
        (D.lk = true ∧ InRange (c.base + BitVec.ofNat 64 D.lockO) 8 q) ∨ q = c.X.it ∨
        (InRange p poolBytes q ∧ ¬ Counts p q ∧
          ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q) →
      d.get? q = m.dmem.get? q) ∧
    (∀ q, PoolFixed T wp c.X.cell q → d.get? q = before.get? q) ∧
    Woken T wp σ.thr before d ∧ (WorkerIdsSet T wp c.X.tbs before → WorkerIdsSet T wp c.X.tbs d) ∧
    (∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ PoolMem p wp T before q) → b ∈ γ.rt.live) ∧
    (∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ γ.rt.live)
  NativeRustcX64.Placed code k → K.back < D.un → D.un < K.done →
  2 ≤ n → S + drainFrame + 8 ≤ c.S → FrameOk K c →
  c.X.it = c.X.tbs 0 + addrOf inTaskDtpoffLabel →
  DrainSpecMachine c.rt S c.X.cell c.X.off →
  PoolReady σ T p wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ before →
  DrainPre S T job c.X.cell 0 0 m → reg m .rdi = p →
  c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel → RtAt c.rt σ m.dmem →
  TlsScratch σ T c.X.tbs c.X.off lines m.dmem →
  (∀ q, scratchRet m (S + drainFrame) q → OffRt σ T c.X.tbs c.X.off lines q) →
  PoolThere S T c.X.tbs c.X.off c.X.cell σ lines job wp m → CounterRoom T job.tasks 0 →
  JoinAt p m.dmem → (unEnv K c p m).WFRo → WordAt m.dmem c.X.it 1 1 →
  (K.itRegs = [] → WordAt m.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat) →
  (D.lk = true → WordAt m.dmem (c.base + BitVec.ofNat 64 D.lockO) 8 lock.toNat) →
  (∀ q, InRange out expected.length q → q ≠ c.X.it ∧ ¬ InRange p poolBytes q) →
  QuietOpen Host.exe c.rt S T wp σ ctx.Slot priv o m J μ →
  ctx.Ok → retOf m = Host.addrOf (k + K.back) →
  (∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m →
    reg st.data .rdi = p → ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) →
  (∀ r v, kn.lookup r = some v → m.regs.get64 r = BitVec.ofNat 64 v) →
  Quiet.check D.pR offs f w (Quiet.start kn) = true →
  (∀ x ∈ tb, x.1 ≤ w) → Quiet.isInstr f[w - 1]? = true →
  (∀ a, (w, a) ∈ tb → ∀ t d, Quiet.Sat ctx t a d →
    rspOf d = c.base + 16#64 ∧ reg d D.pR = p ∧
    (∀ r ∈ K.itRegs, reg d r = c.X.it) ∧ (∀ r ∈ K.lockRegs, reg d r = lock)) →
  (∀ short : Prop, StopsOk (Stp short)) →
  (∀ (short : Prop) stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
    let W := dispOf c.rt S T c.X.tbs c.X.off job c.X.cell σ lines 0 m ctx.Slot priv
      (Stp short) stk mem
    W.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      @Safe (Host.because short) W (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late c.rt T wp c.X.tbs γ.rt d σ' d' → post { γ with rt := σ' } d') X Inv fp) →
  Eventually (step1 Host.exe) (fun u ↦ DrainStop Stp u ∨
    u.pc = Host.addrOf (k + D.un) ∧
    WordAt u.data.dmem lock 4 1 ∧ WordAt u.data.dmem c.X.it 1 1 ∧
    ∃ j < entryClosed, Waited p j u.data.dmem ∧ ∃ σ' ls, result σ' u.data.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦
        st.pc = Host.addrOf (k + K.done) ∧ rspOf st.data = c.base + 16#64 ∧ st.data.df = false ∧
        Waited p j st.data.dmem ∧
        WordAt st.data.dmem c.X.it 1 0 ∧ WordAt st.data.dmem lock 4 0 ∧
        WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
        WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0 ∧
        SameThreads σ σ' ∧ RtAt c.rt σ' st.data.dmem ∧
        PoolReady σ' T p wp c.X.cell ⟨c.X.tbs, c.X.off, ls⟩ st.data.dmem ∧
        result σ' st.data.dmem ∧
        (∀ σ'' d'', Late c.rt T wp c.X.tbs σ' st.data.dmem σ'' d'' → BytesAt d'' out expected)) u) o

/-- C12.13, the form of `joinedDispatchRelease` that is proved: `IN_TASK` off the statics that a dispatch reads
(`DispatchStatics`: `TOPOLOGY`, `POOL` and `WORKER_ID`), then `joinedDispatchRelease`. -/
def joinedDispatchReleaseAt [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (Stp : Prop → MachineState → Prop) (out : BitVec 64)
    (expected : List UInt8) : Prop :=
  ¬ DispatchStatics c.X.cell c.X.it →
    joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ Stp out expected

end

end ProverFVDraft.Runtime
