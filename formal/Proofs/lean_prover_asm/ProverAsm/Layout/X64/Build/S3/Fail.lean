module

public import ProverAsm.Layout.X64.Build.S3.Join
public import ProverAsm.Layout.X64.Build.CalleesAlloc

/-!
# From the build's fragment's start (118) to D3's start (1856): the only stop is a failed allocation (x86-64)

`build_1856_fail`: `build_1856` at the stops of a failed `Vec` allocation (`FailStop`), for arguments that refute the
panics (`StopFacts`), with the callees from their placed code.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build.S3

public section

/-- **The callees' code**: `do_reserve_and_handle` with `finish_grow`, the sorts, and `block_lanes_into` with its
`lanes` closure and `linear`. -/
structure Callees1856 [Host] (kr kf kb kl kn : Nat) : Prop where
  reserve : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr
  grow : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf
  sort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced
  blockLanes : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kb
  lanes : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kl
  linear : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kn

/-- **118 to 1856, or a failed allocation**: no panic and no capacity overflow. The allocator takes `Sl` bytes of
stack, the runtime's functions that the build calls `Sr`, the sort `Ss`. -/
theorem build_1856_fail [Host] {rt : Runtime} {S Sl Sr Ss Sd : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {cd kt kj kr kf kb kl kn : Nat} {m0 : MachineData} (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj) (hc : Callees1856 kr kf kb kl kn)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hf : StopFacts a)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hSo : 13696 ≤ Ss) (hSl : Sl + 1400 ≤ Sr) (h744 : 744 ≤ Sl)
    (hSn : ProverAsm.Statement.Keccak.linearStack ≤ Sl) (hmal : MallocSpec rt Sr) (hmalL : MallocSpec rt Sl)
    (hcalL : CallocSpec rt Sl) (hreL : ReallocSpec rt Sl) (hfreeL : FreeSpec rt Sl) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hms : MemsetSpec rt Sr) :
    Eventually (step1 Host.exe) (At1856 FailStop none rt S σ0 T pool wp cell sc a cd tb m0) ⟨m0,
        Host.addrOf (cd + 118)⟩ :=
  haveI := StopOk.failStop hf
  build_1856 hp hpT hpJ h hSr hSs hmal htls hplt hd hbud hSd hal hfree
    (.of_placed hc.reserve hc.grow hmalL hreL (by omega)) (.of_placed hc.sort hSo) hms
    (.of_placed hc.blockLanes hc.lanes hc.linear hmalL hcalL hfreeL hSl hSn h744)

end

#guard_axioms build_1856_fail

end ProverAsm.Layout.X64.Build
