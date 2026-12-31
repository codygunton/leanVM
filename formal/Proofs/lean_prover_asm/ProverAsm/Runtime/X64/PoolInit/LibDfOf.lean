module

public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Runtime.X64.Topology.Top.Init
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# `LibDf` from the pinned setups

`libDf_of_library`: the pinned code of the two setups keeps the direction flag, from the library's contracts and the contract of
`perf_cores`. So `LibDf` asks of the C library the flag at `bcmp` only.

**Two premises are not proved here.** `hcore`: `perf_cores` has its contract, its stops being stop entries. `hend`: from each named end of
`POOL`'s setup the run goes on to a stop entry; after a refused thread that is a claim on the code after it, which waits for the lock of `stderr`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (PoolInitIn LibDf)

public section

/-- **`LibDf` at `B` bytes from the library's contracts at `Sl`**: `Sc` is the stack of `POOL`'s setup, `Sp` that of `perf_cores`. -/
theorem libDf_of_library [Host] {rt : Runtime} {Sl Sc Sp B Sw lib k ki kc off : Nat} {tb : BitVec 64} {A : Attrs} {K : PthreadKeys}
    {W : MachineState → Prop} (hp : SetupPlaced k) (L : LibraryAt rt Sl tb) (hcmp : BcmpSpecDf Sl) (hl : Sl + 400 ≤ Sc) (hc : 416 ≤ Sc)
    (hB : Sc + 896 ≤ B) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc Sl off A K Sw lib W)
    (hend : ∀ st, PoolEnd k W st → Eventually (step1 Host.exe) AtStop st)
    (hi : NativeRustcX64.Placed Topo.Init.codeI ki) (hi' : NativeRustcX64.Placed Topo.Init.codeC kc) (ht0 : addrOf topologyLabel ≠ 0)
    (hcore : Topo.PerfCoresIn AtStop rt Sp tb) (hSp : Sp + 176 ≤ B) : LibDf rt B tb off where
  bcmp := hcmp.up (by omega)
  topology := by
    obtain ⟨_, hp1⟩ := hp.once
    exact (Topo.Init.topologyInit_df hi hi' (OnceWalk.onceCall_spec hp1) hcore ht0).up hSp
  pool := fun σ T m hm ↦ (poolInitIn_of_library hp L hl hc hB hP H σ T m hm).bind fun st h ↦
    h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ (hend st h).mono fun _ h' ↦ .inr h'

end

#guard_axioms libDf_of_library

end ProverAsm.Runtime.X64.PoolInit
