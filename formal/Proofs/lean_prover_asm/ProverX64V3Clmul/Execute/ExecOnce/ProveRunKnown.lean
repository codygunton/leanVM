module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.RunFew
public import ProverX64V3Clmul.Runtime.RefusalCause
import ProverAsm.Heavy

/-!
# One call of Prove, where a stop inside `POOL`'s setup has its cause (x86-64)

`prove_run` says of a stop inside `POOL`'s setup that it is at a stop entry. Here it is in a set `E` of named ends:

- **`prove_run_pool`**: from a contract of the setup with the ends `E` for the calls that a possible run makes (`OrUnmet`). `RunOut` is stated with `OrUnmet E`, and the last part says that each stop of the run
  has its end in `E` itself;
- **`prove_run_known`**: with `KnownEnd` for `E`, from the premises of `poolInitIn_known`. So a stop inside the setup is a failed allocation, a refused thread or an assertion on a thread's attributes, where
  for each refusal a possible run from the entry to the stop makes the call and it returns an error, the used up thread ids with std's counter at its last value, an end of a new thread's start (`W`), or no memory for a destructor's record.

It is not said that this run made the call. For a given execution `poolInit_along` (`PoolTrace.lean`) says it, from the setup's own call on. An end inside `TOPOLOGY`'s setup can still be any of its contract (`TopologyInitEnd`), so any stop entry.

**Open**: the premises of `poolInitIn_known`, above all `FewThreads` and the contract of a new thread's start (`SpawnExternal`). No theorem gives them for a process.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps OrUnmet PoolInitIn.up FewThreads KnownEnd poolInitIn_known)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}

/-- **`prove_run_pool` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_run_pool_causes {E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The setup's contract with its ends named, at the library's stack. It is added to the trusted contracts of the library (`B`), not in their place.
    (hP : ProverX64V3Clmul.DispKit.PoolInitIn (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) b.rt b.rt.budget tb off)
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
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) E' Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes hLc (md := md) (W := fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩ st) hmd (fun _ h ↦ .inl (.stop h)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun _ ↦ ⟨fun _ _ _ h ↦ h, fun hS _ _ ↦ hP.up hS⟩)
    hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, h, h'⟩ ↦ ⟨l, h, h', fun _ ↦ RunStop.met⟩

variable {Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop}

/-- **`prove_run` where `POOL`'s setup ends in `E`** in the calls that a possible run makes. The last part: a stop of the run has its end inside `POOL`'s setup in `E`.
Limit: the contract of `start` (`hstart`) is a premise. By reading the source, it has no end for a refused request for random bytes: coverage of a real process is not established. -/
theorem prove_run_pool {E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The setup's contract with its ends named, at the library's stack. It is added to the trusted contracts of the library (`B`), not in their place.
    (hP : ProverX64V3Clmul.DispKit.PoolInitIn (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) b.rt b.rt.budget tb off)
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
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) E' LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_pool_causes hasAlloc_cause hmd hP hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run_known` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_run_known_causes
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec b.rt S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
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
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_pool_causes hLc hmd (poolInitIn_known hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run` with the cause of each stop inside `POOL`'s setup** (`KnownEnd`), where each possible run has few threads.
Limit: the contract of `start` (`hstart`) is a premise. By reading the source, it has no end for a refused request for random bytes: coverage of a real process is not established. -/
theorem prove_run_known
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec b.rt S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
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
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_known_causes hasAlloc_cause hmd hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_pool
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_pool_causes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_known
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_known_causes
