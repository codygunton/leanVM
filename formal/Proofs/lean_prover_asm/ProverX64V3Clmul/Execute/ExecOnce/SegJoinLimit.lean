module

public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinIn
public import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# After the launch, an internal stop of a claim has a cause in the input (x86-64)

**`prove_to_segjoin_limit`**: `prove_to_segjoin` with the claims' stops in `LimitStop x.adv`: a failed allocation; or, only if some instruction's hints look at more than `2 ^ 30 - 8` cells
(`eventsFit x.adv = false`), a capacity overflow or `resume_unwind`. No premise is added. The stops inside `POOL`'s setup stay as they are. `limitStop_claim`: these are stops of `prove_to_segjoin`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Runs RunsBy StopsIn EndsIn PoolInitIn SetupStopIn SetupStopOf SetupsEnd callOrStop_tied eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin joins_of_launch)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Execute.SegRun.Top (LimitStop limitStop_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

public section

/-- **It is one of the stops of `ClaimStop`.** -/
theorem limitStop_claim [Kraken.Labels] {adv : LeanVM.Prover.Exec.Advice} {st : MachineState} (h : LimitStop adv st) : ClaimStop st := claimStop_of h.join

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_to_segjoin` with the cause of the claims' internal stops.**
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes; by reading, no real process meets it for every state. -/
theorem prove_to_segjoin_limit
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEndIn (LimitStop x.adv) C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_segjoin_at hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex limitStop_ok fun hsp hser _ ↦ .limit (execCode_of_listPlaced hl).2.1.merge (.of_contracts B.contracts) hv hsp hser fun _ _ ↦ trivial

end

#guard_axioms limitStop_claim
#guard_axioms prove_to_segjoin_limit

end ProverX64V3Clmul.Execute.ExecOnce
