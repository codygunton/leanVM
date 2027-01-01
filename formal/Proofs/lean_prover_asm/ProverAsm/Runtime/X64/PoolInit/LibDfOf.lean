module

public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Runtime.X64.Topology.Top.Init
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# `LibDf` from the pinned setups

`libDf_of_library`: the pinned code of the two setups keeps the direction flag, from the library's contracts and the contract of
`perf_cores`. So `LibDf` asks of the C library the flag at `bcmp` only.

**One premise is not proved here.** `hcore`: `perf_cores` has its contract, its ends being the named ones of `TOPOLOGY`'s setup. `POOL`'s setup is proved with its named ends (`poolInitEnds_of_spawn`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (LibDf)

public section

/-- **`LibDf` at `B` bytes from the library's contracts at `Sl`**: `Sc` is the stack of `POOL`'s setup, `Sp` that of `perf_cores`. -/
theorem libDf_of_library [Host] {rt : Runtime} {Sl Sc Sp B Sw lib k ki kc off : Nat} {tb : BitVec 64} {A : Attrs} {K : PthreadKeys}
    (hp : SetupPlaced k) (L : LibraryAt rt Sl tb) (hcmp : BcmpSpecDf Sl) (hl : Sl + 400 ≤ Sc) (hc : 416 ≤ Sc)
    (hB : Sc + 896 ≤ B) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc Sl off A K Sw lib StartRefused)
    (hi : NativeRustcX64.Placed Topo.Init.codeI ki) (hi' : NativeRustcX64.Placed Topo.Init.codeC kc) (ht0 : addrOf topologyLabel ≠ 0)
    (hcore : Topo.PerfCoresIn (TopologyInitEnd AtStop rt) rt Sp tb) (hSp : Sp + 176 ≤ B) : LibDf rt B tb off where
  bcmp := hcmp.up (by omega)
  topology := by
    obtain ⟨_, hp1⟩ := hp.once
    exact (Topo.Init.topologyInit_df hi hi' (OnceWalk.onceCallOr_of_placed hp1) hcore ht0).up hSp
  pool := by
    obtain ⟨_, hp0⟩ := hp.entry
    obtain ⟨_, hp1⟩ := hp.once
    exact (poolInitEnds_of_spawn hp0 hp1 hp.loop hP H hl hc L.malloc L.realloc (L.memalign.up (by omega)) L.memcpy L.cxa (L.tls.up (by omega)) L.plt).up hB

end

#guard_axioms libDf_of_library

end ProverAsm.Runtime.X64.PoolInit
