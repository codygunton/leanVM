module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverX64V3Clmul.Runtime.RefusalCause
import ProverAsm.Heavy

/-!
# The direction flag at the library's calls, `POOL`'s setup with its named ends

`LibDf.known`: `LibDf` where `POOL`'s setup returns with the flag clear, or is at an end of `KnownEnd`: a failed allocation, a refusal of the C library
with its refused call, or an end of a new thread's start, in `W`. **`LibDf.known_start`**: with the refusals of a new thread's start (`StartRefusedBy`) for `W`. So of `POOL`'s setup `LibDf` asks for nothing beyond the premises of `poolInitIn_known`: the flag at its return is proved.

**`W` and `s0` are chosen by the user**: with every state in `W`, or with an `s0` from which no run comes to the setup, the field `pool` says nothing. `s0` must be the first state of the execution.

An end after a refusal is an address of the setup's own code, not a stop entry. What the code does from there is not said.

**Open**: the flag at the return of `bcmp` and of `TOPOLOGY`'s setup, and the premises of `poolInitIn_known`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off Sc S0 k k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat} {W : MachineState → Prop} {s0 : MachineState}

/-- **`LibDf` on the possible runs from `s0`, with few threads**, from the flag at `bcmp` and at `TOPOLOGY`'s setup: `POOL`'s setup ends in `KnownEnd`. -/
theorem LibDf.known (hcmp : BcmpSpecDf rt.budget) (htopo : Topo.TopologyInitDfIn AtStop rt rt.budget tb)
    (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : LibDf (OrUnmet (KnownEnd k W s0) s0) rt rt.budget tb off where
  bcmp := hcmp
  topology := htopo
  pool := poolInitIn_known hfew hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt

/-- **`LibDf.known` with no free set**: an end of a new thread's start is a refused call of the C library (`StartRefusedBy`). `s0` stays free: it is the first state of the execution. -/
theorem LibDf.known_start (hcmp : BcmpSpecDf rt.budget) (htopo : Topo.TopologyInitDfIn AtStop rt rt.budget tb)
    (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnKnown rt Sc S0 off A K Sw lib)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : LibDf (OrUnmet (KnownEnd k StartRefusedBy s0) s0) rt rt.budget tb off :=
  .known hcmp htopo hfew hb hp0 hp1 hp hP H.external hS hS' hmal hre hpos hmc hcxa htls hplt

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.LibDf.known
#guard_axioms ProverX64V3Clmul.DispKit.LibDf.known_start
