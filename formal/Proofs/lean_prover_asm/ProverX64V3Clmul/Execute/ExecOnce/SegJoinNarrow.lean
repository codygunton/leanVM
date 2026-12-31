module

public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinIn
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# After the launch, the claims of `segments::run` stop only at a failed allocation (x86-64)

**`prove_to_segjoin_narrow`**: `prove_to_segjoin` with the stops of the claims in `AllocAbort`, for hints that look at few cells (`eventsFit`). So the run has no capacity overflow and
no `resume_unwind` between the launch of the first dispatch, or the end of its setup, and the workers' join. No premise of the statement gives that bound. The stops inside `POOL`'s
setup stay (`PoolStopIn`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Execute.SegRun.Top (PlanStops runFits_start)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
<<<<<<< HEAD
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.DispKit (RunsBy)
=======
open ProverX64V3Clmul.Shim.StartK (startWrites)
>>>>>>> bb17f27d8a4946f7ad58e3182ee1549d7420f982

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_to_segjoin_narrow`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_segjoin_narrow_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The bound on the hints, which no premise of the statement gives.
    (hf : eventsFit x.adv = true) :
    Eventually (step1 Host.exe) (fun st ↦ SegJoinEndIn AllocAbort C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_segjoin_at_or hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex allocAbort_ok fun hsp hser _ ↦
    .narrow (execCode_of_listPlaced hl).2.1.merge (.of_contracts B.contracts) (runFits_start hv hsp hser hf) fun _ _ ↦ trivial

/-- **From `leanvm_prover_prove`'s entry to the completed events of the first dispatch**, with a failed allocation as the only stop of the claims. The premises are those of
`prove_to_segjoin`, and `hf`: the hints look at few cells. -/
theorem prove_to_segjoin_narrow
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The bound on the hints, which no premise of the statement gives.
    (hf : eventsFit x.adv = true) :
    Eventually (step1 Host.exe) (SegJoinEndIn AllocAbort C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_segjoin_narrow_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex hf).mono
    fun _ h ↦ h.resolve_right (·.1)

end

#guard_axioms prove_to_segjoin_narrow_or
#guard_axioms prove_to_segjoin_narrow

end ProverX64V3Clmul.Execute.ExecOnce
