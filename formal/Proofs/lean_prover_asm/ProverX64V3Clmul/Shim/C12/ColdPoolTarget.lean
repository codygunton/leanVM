import ProverX64V3Clmul.Runtime.ColdSetups
import ProverAsm.Heavy

/-!
# C12.08: `POOL`'s setup in a first call

`coldPoolReturn` is the statement that `coldPool_ends` proves. `ProverAsm.Witness.StopRun.pool_conditions_stops_early` shows its premises together, in a run that stops at its first allocation.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

/-- **C12.08: `POOL`'s setup, called while `POOL` is not initialized, returns with the pool ready for the first dispatch, or it is at a named end.** On its return each worker `i` has its thread record in the runtime's memory (`ThreadRec`). The ends are a failed
allocation, a refused thread, an end of a new thread's start, and no memory for a destructor's record (`PoolSetupEnd`).

**The ends of a new thread's start are `Spawn.StartRefused`**, the ones its own code has: the thread could not make or set its thread-local key,
or the process is at `abort`. The contracts of `pthread_create` and of the start (`SpawnExternal`) are taken for these ends, not for a set of the
caller's choice: so a run that stops anywhere else does not meet the end as a start's.

**Premises.** The placed code; the contracts of the C library, a new thread's start among them (`SpawnExternal`); and three conditions on the runs of this call: few processors (`ProcessorsFew`), thread ids left (`IdsLeft`), and the thread attributes taken (`AttrsTaken`).

**A worker may run before the setup returns.** So where it has not published its handle, its thread-local `CURRENT` is `0` or holds the thread's record (`ThreadRec` has both cases). -/
def coldPoolReturn : Prop :=
  ∀ [Host] {rt : Runtime} {tb : BitVec 64} {σ : RtState} {m : MachineData} {T Sc S0 off k k0 k1 : Nat} {cell : BitVec 64} {line : BitVec 64 × Nat}
    {A : Attrs} {K : PthreadKeys} {Sw lib : Nat},
    -- the entry of a first call, and the conditions on its runs
    PoolInitPre rt rt.budget σ T tb off m → ColdPool rt.budget σ T tb cell off line m → rt.current = addrOf currentDtpoffLabel →
    ProcessorsFew ⟨m, Kraken.label! poolInitLabel⟩ → IdsLeft ⟨m, Kraken.label! poolInitLabel⟩ → AttrsTaken ⟨m, Kraken.label! poolInitLabel⟩ → initStack Sc ≤ rt.budget →
    -- the placed code
    NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0 → NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1 → LoopPlaced k → addrOf poolLabel ≠ 0 →
    -- the C library
    SpawnExternal rt Sc S0 off A K Sw lib ProverAsm.Runtime.Spawn.StartRefused → S0 + 400 ≤ Sc → 416 ≤ Sc → MallocSpec rt S0 → ReallocSpec rt S0 → PosixMemalignSpec rt Sc → MemcpySpec rt S0 → CxaThreadAtexitSpec rt S0 →
    TlsGetAddrSpec rt Sc tb → PltJmp "__tls_get_addr" →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ' p wp, PoolSetUp rt rt.budget σ σ' T tb p wp off m st.data ∧ PoolReady σ' T p wp cell (setUpScratches σ' off line) st.data.dmem ∧
        ∀ i, 0 < i → i < T → ThreadRec (addrOf currentDtpoffLabel) σ' st.data.dmem i) ∧ st.data.df = false) ∨
      PoolSetupEnd k ProverAsm.Runtime.Spawn.StartRefused ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩

theorem coldPoolReturn_holds : Deployment.C12.Target.coldPoolReturn :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hpre hc hcur hfew hids hattr hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt ↦
    coldPool_ends hpre hc hcur hfew hids hattr hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt

end

#guard_axioms coldPoolReturn_holds

end Deployment.C12.Target
