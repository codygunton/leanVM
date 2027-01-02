module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunKnown
public import ProverX64V3Clmul.Runtime.SetupRoom
import ProverAsm.Heavy

/-!
# One call of Prove in a run with few threads and thread ids left (x86-64)

**`prove_run_room`**: `prove_run_known` with the premise `IdsLeft` more. A stop inside `POOL`'s setup is then a failed allocation, a refused thread or an assertion on a thread's attributes, where for each refusal a
possible run from the entry to the stop makes the call and it returns an error, an end of a new thread's start (`W`), or no memory for a destructor's record.

**Open**: `FewThreads` and `IdsLeft`, which no theorem gives for a process, and the other premises of `prove_run_known`.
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
open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf OrUnmet FewThreads IdsLeft RoomEnd poolInitIn_room)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
variable {Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop}

/-- **`prove_run_room` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_run_room_causes
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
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
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_pool_causes hLc hmd (poolInitIn_room hfew hids hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run_room` within the limit, with the cause of each listed stop** (`hfit`): at the entry of a failed allocation (`AllocAbort`), or an end of `TopologyInitEnd` inside the
setup of `TOPOLOGY`, or an end of `RoomEnd` inside `POOL`'s setup. As in `prove_run_fit`, the first stop is the first of this narrow list, so it stands beside `prove_run_room`.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
Limit: the contract of `start` (`hstart`) is a premise. By reading the source, it has no end for a refused request for random bytes: coverage of a real process is not established. -/
theorem prove_run_room_alloc
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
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
      RunOut .alloc (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        AllocAbort q ∨ SetupStopOf (TopologyInitEnd AtStop) (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨ ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧
          PoolStopInOf (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_pool_causes (md := .alloc) hasAlloc_alloc hfit (poolInitIn_room hfew hids hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h, h1⟩ ↦ ⟨l, hl, h, fun q hq ↦ (h1 q hq).allocOnly⟩

/-- **`prove_run_known` where the thread ids are not used up** (`hids`): the end `IdsUsedUp` is gone.
Limit: the contract of `start` (`hstart`) is a premise. By reading the source, it has no end for a refused request for random bytes: coverage of a real process is not established. -/
theorem prove_run_room
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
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
      RunOut md (fun st ↦ TopologyInitEnd AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md (TopologyInitEnd AtStop) (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md (TopologyInitEnd AtStop) (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_room_causes hasAlloc_cause hmd hfew hids hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_room
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_room_causes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_room_alloc
