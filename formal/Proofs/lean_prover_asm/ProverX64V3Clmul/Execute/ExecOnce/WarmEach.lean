module

public import ProverX64V3Clmul.Execute.ExecOnce.EachCall
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWarm
import ProverAsm.Heavy

/-!
# A later call of Prove, with the pool set up, on each given execution of it (x86-64)

**`prove_warm_at`**: `prove_warm` on one modeled execution `t'` that is given first (`Trace`). `POOL` is set up at Prove's entry, the hints are within the limit, and the statement's executor halts. Then there is a place `n` up to which `WarmEnd` holds of the states of `t'`: it has a state at a
return before `cpu::prove`'s call, at a return with status 18, at 2658 with all that the next stage gets, or at a failed allocation (`prove_run_warm_at` also has all steps of the run, in their order); or `n` is in `Refused`, where the system refused `start` its random bytes. **No end is listed as a stop inside a setup.** That the run calls neither setup is not said. A failed allocation is `AllocAbort`, which speaks of addresses of labels. A set-up pool does not say that the random bytes come:
`start` asks for them where this thread has not drawn its keys.

**Not said.** That a call returns a proof: nothing is said after 2658. That only one case holds, that an execution exists, or that no earlier state is at the same address. An input on which the executor fails is not covered.

**Open**: that a call that has returned a proof leaves the pool set up (`¬ PoolUninit`), and the premises of `prove_warm` but the contract of `start`. A process with one thread never sets the pool up, so this does not speak of it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List
open ProverX64V3Clmul.DispKit (Met Trace)

public section

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k0 ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_run_warm` on each execution**: with all steps of the run in their order (`RunOut`), and no state listed as a stop inside a setup. -/
theorem prove_run_warm_at {ex : Execution x.prog}
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R) :
    ∃ n, Met t' (RunOut .alloc AtStop (fun _ ↦ False) (fun _ ↦ False) AllocCause C₀ b tb off cd S k0 ks ke M t x Rp) n ∨ Refused n :=
  prove_run_causes_trace (C₀ := C₀) (md := .alloc) hasAlloc_alloc hfit (fun _ h ↦ h) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun hu ↦ absurd hu hpool) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts ht h0 hstart

/-- **A later call, in a process whose pool is set up, on each execution**, in short: no end is listed as a stop inside a setup. -/
theorem prove_warm_at {ex : Execution x.prog}
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R) :
    ∃ n, Met t' (WarmEnd C₀ b tb off cd M t x Rp) n ∨ Refused n :=
  (prove_run_warm_at (C₀ := C₀) hpool hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts ht h0 hstart).imp fun _ h ↦ h.imp_left (·.mono fun _ _ h ↦ h.warm hv)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_warm_at
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_warm_at
