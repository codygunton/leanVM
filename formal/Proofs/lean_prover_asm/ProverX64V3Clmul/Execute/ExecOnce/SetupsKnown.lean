module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
public import ProverX64V3Clmul.Runtime.PoolTraceEnds
import ProverAsm.Heavy

/-!
# The ends of the two setups on one given execution, with `POOL`'s named (x86-64)

**`setupsEnd_known`**: on one execution `r` a stop inside `POOL`'s setup is one of `SetupEndOn`: a failed allocation, a refused thread, an assertion on a thread's attributes, the used up thread ids, an end of a new thread's start in `W`, or no memory for a destructor's record, each at its place in `r`. An end inside `TOPOLOGY`'s setup is any end of its contract (`TopologyInitEnd`), with its call in `r`
(`TopoOwn`).

**Open**: the premises, above all the bound on the threads (`hfew`) and the contract of a new thread's start (`SpawnExternal`). No theorem gives them for a process. The case `other` of the sets.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.DispKit
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off Sw So Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop} {r : Nat → MachineState}

/-- **The two setups' ends on `r`, with `POOL`'s named.** -/
theorem setupsEnd_known (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec b.rt S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr") : SetupsEnd (OrOff (TopoOwn r b.rt tb) r) (OrOff (SetupEndOn kl W b.rt tb off r) r) b.rt tb off :=
  ⟨(setupsEnd_run hr hbase B).topo, fun hS'' _ _ ↦ (poolInitIn_on hr hbase hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt).up hS''⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupsEnd_known
