import ProverX64V3Clmul.Shim.C12.JoinedRelease
import ProverAsm.Heavy

/-!
# C12.13: the wait of a published dispatch and the release of its locks

`joinedDispatchRelease` is the corrected text: one new premise, then the first text word for word. It is `ProverFVDraft.Runtime.joinedDispatchReleaseAt` by definition (`joinedDispatchRelease_eq`), so the landed theorem proves it (`joinedDispatchRelease_holds`).
-/

namespace Deployment.C12.Target

section

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (JoinAt)
open ProverAsm.Statement.Commit.X64

/-- **C12.13: from the opening of a published dispatch the machine waits for the workers, then releases the dispatch's lock.** When the wait ends, `j` workers have joined, `0` included, and the job's result is in place. After the release the pool is ready for the next
dispatch, and what a worker does later leaves the result as it is. The caller gives the result `expected` from the job's meaning. `m` is the state of the call of `drain` in the sequential view, and `before` the memory before the publication.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The release clears the thread-local flag `IN_TASK`, and at the end the statics that a dispatch reads must be as before. In the first text nothing keeps `IN_TASK` out of these statics, so it can not be proved.

**Weaker**: `IN_TASK` is off these statics (`DispatchStatics`: `TOPOLOGY`, `POOL` and `WORKER_ID`). It is the only new premise, a fact of the linked file.

**Stronger**: nothing. -/
def joinedDispatchRelease [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (out : BitVec 64)
    (expected : List UInt8) : Prop :=
  ¬ DispatchStatics c.X.cell c.X.it →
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
    Woken T wp σ.thr before d ∧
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
  (∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
    let W := dispOf c.rt S T c.X.tbs c.X.off job c.X.cell σ lines 0 m ctx.Slot priv
      (fun _ ↦ False) stk mem
    W.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe W (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late c.rt T wp c.X.tbs γ.rt d σ' d' → post { γ with rt := σ' } d') Inv fp) →
  Eventually (step1 Host.exe) (fun u ↦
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

theorem joinedDispatchRelease_eq : @Deployment.C12.Target.joinedDispatchRelease = @ProverFVDraft.Runtime.joinedDispatchReleaseAt := rfl

theorem joinedDispatchRelease_holds [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (out : BitVec 64) (expected : List UInt8) :
    Deployment.C12.Target.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ out expected :=
  ProverFVDraft.Runtime.joinedDispatchReleaseAt_holds D k n S c σ lines before m o offs kn priv J μ out expected

end

#guard_axioms joinedDispatchRelease_eq
#guard_axioms joinedDispatchRelease_holds

end Deployment.C12.Target
