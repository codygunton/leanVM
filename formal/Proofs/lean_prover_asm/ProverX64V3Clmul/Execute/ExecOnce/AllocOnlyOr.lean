module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.CallOr
public import ProverX64V3Clmul.Execute.ExecOnce.CallAllocOnly
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunExact
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWarm
import ProverAsm.Heavy

/-!
# The runs with few stops, where `start` may stop in a further set `E'` (x86-64)

`prove_run_allocOnly`, `prove_run_allocOnly_exact`, `prove_warm`, `prove_fault_allocOnly` and `prove_call_allocOnly` ask of `start`, at the one call that Prove makes, that it returns or fails to
allocate (`StartEnds AllocAbort`). Here it may also stop in `E'`. Each has the ends of its theorem without `_or`, or a state in `E'`:

- `prove_run_allocOnly_or`, `prove_run_allocOnly_exact_or`, `prove_warm_or`: from `prove_run_causes_or`;
- `prove_fault_allocOnly_or`: from `prove_to_call_or` and `fault_allocOnly_of_known`;
- **`prove_call_allocOnly_or`**: on the list of all states of the run.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf SetupStopIn runs_steps eventually_runsBy)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Runtime.X64 (AllocExact StopsInj)
open scoped List

public section

variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {ex : Execution x.prog}

/-- **`prove_run_allocOnly`, where `start` may also stop in `E'`**: its ends on the list of all states of the run, or a state in `E'` on it. -/
theorem prove_run_allocOnly_or
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ ((RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf (TopologyInitEnd AtStop) (PoolStops b tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ∨
      ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes_or (md := .alloc) hasAlloc_alloc hfit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩))) hl hm hp hcd hpl hks hke L E hlk hxo B hge
    h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.imp_left fun h ↦ ⟨h, fun _ ↦ RunStop.allocOnly⟩⟩

/-- **`prove_run_allocOnly_exact`, where `start` may also stop in `E'`.** `hi` is a check on the linked file, which no file is shown to pass here. -/
theorem prove_run_allocOnly_exact_or
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ ((RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (PoolStops b tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf (TopologyInitEnd AtStop) (PoolStops b tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q)) ∨
      ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_allocOnly_or hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦
    ⟨l, hl, h.imp_left fun ⟨h, _⟩ ↦ ⟨h, fun _ ↦ RunStop.allocOnly_exact hi⟩⟩

/-- **`prove_warm`, where `start` may also stop in `E'`**: in a process whose pool is set up, an end of `WarmEnd` on the list of all states of the run, or a state in `E'` on it. -/
theorem prove_warm_or
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (WarmEnd C₀ b tb off cd M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes_or (md := .alloc) (W := AtStop) (Et := fun _ ↦ False) (Ep := fun _ ↦ False) hasAlloc_alloc hfit (fun _ h ↦ h) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun hu ↦ absurd hu hpool)
    hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.imp_left (·.warm hv)⟩

/-- **`prove_fault_allocOnly`, where `start` may also stop in `E'`.** -/
theorem prove_fault_allocOnly_or {pc : Nat} {f : Exec.Fault}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx' : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ E' st)
      ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  exact (prove_to_call_or (C₀ := C₀) hl hp L.path hlk hxo B I hMx hstart).bind fun _ ⟨h, hr⟩ ↦
    h.elim (fun h ↦ (fault_allocOnly_of_known hfit hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx' h hr).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`prove_call_allocOnly`, where `start` may also stop in `E'`**: on the list of all states of the run, an end of `CallEndAlloc`, or a state in `E'` on it. -/
theorem prove_call_allocOnly_or
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q))
      ⟨b.m0, Host.addrOf b.k⟩ := by
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  -- an end at one state is an end on the path to it
  have path : ∀ {P : MachineState → Prop}, Eventually (step1 Host.exe) (fun st ↦ P st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ → (∀ st l, st ∈ l → P st → CallEndAlloc Block b tb off cd S k ks ke M t x l) →
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q))
        ⟨b.m0, Host.addrOf b.k⟩ := fun h f ↦
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st ⟨h, hr⟩ ↦ by
      obtain ⟨l, hl⟩ := runs_steps hr
      exact ⟨_, hl, h.imp (f _ _ (by simp)) fun h ↦ ⟨st, by simp, h⟩⟩
  have early : ∀ {st : MachineState} {l : List MachineState}, st ∈ l → EarlyBack (Block := Block) noRun b tb off M x st → CallEndAlloc Block b tb off cd S k ks ke M t x l := fun hm h ↦
    .refused hm h (noRun_status hv hrate hbuf h.ret.2.2.2.2.1)
  by_cases hρ : x.RateOk
  swap
  · exact path (prove_rate_or (C₀ := noRun) hl hm hp hcd L.path hlk hxo B I hMx hstart hρ) fun st l hm h ↦ h.elim (.returned hm) fun h ↦ h.elim (early hm) fun h ↦ .stopped hm (.inl h)
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · -- the statement's executor fails
    refine path (prove_fault_allocOnly_or (C₀ := noRun (Block := Block)) hfit hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx) fun st l hm h ↦ ?_
    rcases h with h | h | h | h
    · exact .returned hm h
    · exact early hm h
    · exact .stopped hm (.inl h)
    · exact .stopped hm (.inr (.inl h))
  · -- it halts
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    refine (prove_run_causes_or (C₀ := noRun (Block := Block)) (md := .alloc) hasAlloc_alloc hfit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)))
      hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx Rp hparts).mono fun st ⟨l, hs, h⟩ ↦ ⟨l, hs, ?_⟩
    rcases h with h | h
    swap
    · exact .inr h
    refine .inl ?_
    have last : ∀ {l' L' : List MachineState} {q : MachineState}, l' ++ [q] <+ L' → q ∈ L' := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
    cases h with
    | refused path _ back => exact early (last path) back
    | late path _ _ made serial back =>
      have ret := back.ret
      exact .returned (last path) ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .stack hρ hx (back.large.proof_none hv made serial hx Rp hparts) back.status back.output, back.state⟩
    | built path started at_ made serial fits call steps passes ready => exact .built hρ hx path started at_ made serial fits call steps passes ready
    | stopped mem stop _ _ _ => exact .stopped mem stop.allocOnly

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_allocOnly_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_allocOnly_exact_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_warm_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_allocOnly_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_allocOnly_or
