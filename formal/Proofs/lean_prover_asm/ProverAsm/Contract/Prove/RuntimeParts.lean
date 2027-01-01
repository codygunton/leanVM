module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Runtime.X64.PoolInit.LibDfOf
public import ProverAsm.Runtime.X64.Topology.PerfCores.Contract
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.Topology.Top.Init
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The runtime's contracts from the placed code and what is not proved of it

`RuntimeContracts`, a premise of the end theorems, has four contracts of pinned code beside those of the C library: `Once::call`'s, the
two setups' (`TOPOLOGY`, `POOL`) and `drain`'s. Here `Once::call`'s comes from the placed code
(`ListPlaced`) alone, and the two setups' from it and the smaller premises below.

- `OnceParts`: `RuntimeContracts` without `Once::call`'s contract. `runtimeContracts_iff_once`: with the placed code the two say the same.
- `RuntimeParts.libDf`: `LibDf` from the same parts and `bcmp`'s contract with the flag.
- **`RuntimeParts`**, `RuntimeParts.contracts`: also without the contracts of the two setups. What it takes in their place:
  - `cores`: the contract of `perf_cores`, the one function of `TOPOLOGY`'s setup that is not proved;
  - `threads`: the C library's functions for threads, and a worker's start (`SpawnExternal`). Also that
    `RUST_MIN_STACK` is not set, and that a new thread's stack has room for std's default of 2 MiB (`StackLeft`);
  - `topologyAt`, `poolAt`: `TOPOLOGY` and `POOL` are not at the address 0; and five bounds on the stacks (`room…`).

**What stays assumed.** `perf_cores` and a worker's start are pinned code with no proof here. `drain`'s contract
speaks of several threads and is trusted (`TCB-runtime.md`). A refusal of the library is a named end of `POOL`'s setup (`PoolInitEnd`), so nothing is asked of the code after it.
-/

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.PoolInit ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.Topo (PerfCoresIn)
open ProverAsm.Statement.X64

@[expose] public section

/-- **`RuntimeContracts` without `Once::call`'s contract**: the C library's, the two setups' and `drain`'s. -/
structure OnceParts [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  fits : RuntimeFits rt S
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  library : LibraryAt rt S tb
  topology : TopologyInitSpec rt S tb
  pool : PoolInitSpec rt S tb off
  drainAt : DrainSpec rt S cell off
  drain : ∀ S', S ≤ S' → S' ≤ Sw → DrainSpec rt S' cell off

/-- **What `RuntimeContracts` rests on where the ingested functions are placed.** The C library has its contracts with `Sl` bytes of stack,
`perf_cores` with `Sp`, and the pool's setup calls with `Sc`; `lib` is what the library keeps of a new thread's stack. -/
structure RuntimeParts [Host] (rt : Runtime) (Sl Sc Sp Sw lib : Nat) (tb : BitVec 64) (off : Nat) (A : Attrs) (K : PthreadKeys) : Prop where
  fits : RuntimeFits rt rt.budget
  library : LibraryAt rt Sl tb
  cores : PerfCoresIn (TopologyInitEnd AtStop) rt Sp tb
  drain : ∀ S', rt.budget ≤ S' → S' ≤ Sw → DrainSpec rt S' (tb + addrOf workerIdDtpoffLabel) off
  threads : SpawnExternal rt Sc Sl off A K Sw lib StartRefused
  /-- The linker does not place `TOPOLOGY` at the address `0`, which the setup's code takes for "taken". -/
  topologyAt : addrOf topologyLabel ≠ 0
  /-- Nor `POOL`: there the setup's closure panics. -/
  poolAt : addrOf poolLabel ≠ 0
  roomLibrary : Sl + 400 ≤ Sc
  roomSetup : 416 ≤ Sc
  roomPool : Sc + 896 ≤ rt.budget
  roomCores : Sp + 176 ≤ rt.budget
  roomWorker : rt.budget ≤ Sw

end

public section

variable [Host] {rt : Runtime} {S Sl Sc Sp Sw lib : Nat} {tb cell : BitVec 64} {off : Nat} {A : Attrs} {K : PthreadKeys}

/-- The function at place `b` of the directory at place `a`. -/
private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String}
    {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

private theorem isaAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : isaFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 4 rfl hb

private theorem poolAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : poolFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 8 rfl hb

private theorem runtimeAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : runtimeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 10 rfl hb

/-- **`Once::call`'s contract, from the placed code.** -/
theorem onceCall_of_list (h : ListPlaced) (S : Nat) : OnceCallSpec rt S :=
  let ⟨_, hp⟩ := isaAt h 27 rfl
  OnceWalk.onceCall_spec hp

/-- **The code of `POOL`'s setup**, from the list. -/
theorem setupPlaced_of_list (h : ListPlaced) :
    ∃ k, SetupPlaced k ∧ Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k := by
  obtain ⟨k, hk⟩ := poolAt h 12 rfl
  exact ⟨k, {
    entry := poolAt h 11 rfl
    once := isaAt h 27 rfl
    loop := {
      closure := hk
      spawn := {
        new := runtimeAt h 58 rfl
        cstr := runtimeAt h 3 rfl
        grow := isaAt h 37 rfl
        register := runtimeAt h 45 rfl
        drop := runtimeAt h 54 rfl }
      fmt := fmtPlaced h
      getenv := runtimeAt h 29 rfl } }, hk⟩

/-- **With the placed code, `Once::call`'s contract adds nothing.** -/
theorem runtimeContracts_iff_once (h : ListPlaced) : RuntimeContracts rt S Sw tb cell off ↔ OnceParts rt S Sw tb cell off := by
  refine ⟨fun hR ↦ ?_, fun P ↦ ?_⟩
  · have hL := LibraryAt.of_contracts hR.1
    obtain ⟨⟨hf, hc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hP, hD, -⟩, hDs, -⟩ := hR
    exact ⟨hf, hc, hL, hT, hP, hD, hDs⟩
  · have L := P.library
    exact ⟨⟨P.fits, P.cellEq, L.memcpy, L.memmove, L.memset, L.bcmp, L.malloc, L.calloc, L.realloc, L.memalign, L.free, L.futexWake,
      L.tls, L.plt, L.log10, L.cxa, P.topology, P.pool, P.drainAt, onceCall_of_list h S⟩, P.drain, onceCall_of_list h⟩

/-- **`TOPOLOGY`'s setup from `perf_cores`' contract**, from the placed code. -/
theorem topologyInit_of_cores (h : ListPlaced) (hC : PerfCoresIn (TopologyInitEnd AtStop) rt Sp tb) (h0 : addrOf topologyLabel ≠ 0) (hS : Sp + 176 ≤ S) :
    TopologyInitSpec rt S tb := by
  obtain ⟨_, h1⟩ := poolAt h 17 rfl
  obtain ⟨_, h2⟩ := poolAt h 18 rfl
  obtain ⟨_, h3⟩ := isaAt h 27 rfl
  exact ((Topo.Init.topologyInit_in h1 h2 (OnceWalk.onceCallOr_of_placed h3) hC h0).spec fun _ h ↦ h).up hS

/-- **The runtime's contracts from the placed code and `RuntimeParts`.** -/
theorem RuntimeParts.contracts (P : RuntimeParts rt Sl Sc Sp Sw lib tb off A K) (h : ListPlaced) :
    RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨k, hk, -⟩ := setupPlaced_of_list h
  exact runtimeContracts_of_library hk P.library P.roomLibrary P.roomSetup P.roomPool P.fits rfl
    (topologyInit_of_cores h P.cores P.topologyAt P.roomCores) P.drain P.roomWorker P.poolAt P.threads

/-- **`bcmp` and the two setups return with the direction flag clear**: of the C library only `bcmp` is asked to. -/
theorem RuntimeParts.libDf (P : RuntimeParts rt Sl Sc Sp Sw lib tb off A K) (h : ListPlaced) (hcmp : BcmpSpecDf Sl) :
    ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off := by
  obtain ⟨k, hk, -⟩ := setupPlaced_of_list h
  obtain ⟨_, h1⟩ := PlacedCode.poolAt h 17 rfl
  obtain ⟨_, h2⟩ := PlacedCode.poolAt h 18 rfl
  exact libDf_of_library hk P.library hcmp P.roomLibrary P.roomSetup P.roomPool P.poolAt P.threads h1 h2 P.topologyAt P.cores P.roomCores

end

#guard_axioms runtimeContracts_iff_once
#guard_axioms RuntimeParts.contracts
#guard_axioms RuntimeParts.libDf

end ProverAsm.Contract.Prove.PlacedCode
