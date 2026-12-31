module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.PoolInit.Library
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
- **`RuntimeParts`**, `RuntimeParts.contracts`: also without the contracts of the two setups. What it takes in their place:
  - `cores`: the contract of `perf_cores`, the one function of `TOPOLOGY`'s setup that is not proved;
  - `threads`: the C library's functions for threads, and a worker's start (`SpawnExternal`). Also that
    `RUST_MIN_STACK` is not set, and that a new thread's stack has room for std's default of 2 MiB (`StackLeft`);
  - `refused`: after a refusal of the library the pinned code of `POOL`'s setup reaches a stop entry. Its first part is no refusal of the library (`IdExhaustedStops`): when
    std's thread ids are used up, the pinned code that reports it reaches a stop entry;
  - `topologyAt`: `TOPOLOGY` is not at the address 0; and five bounds on the stacks (`room…`).

**What stays assumed.** `perf_cores`, a worker's start and the code after a refusal are pinned code with no proof here. `drain`'s contract
speaks of several threads and is trusted (`TCB-runtime.md`).

**`threads` also speaks of code after a refusal.** Its `WorkerStartSpec` has the ends `AtStop`: a worker's start whose pthread key is refused goes on to a stop entry. The two
functions where such a start ends (`StartRefused`) are no stop entries, so a proof of `WorkerStartSpec StartRefused` does not give it.

**What `refused` and `PoolInitSpec` need of the runtime `rt`, by reading.** After a refused thread the code prints to `stderr`
(`std::io::stdio::__eprint`) before it aborts, and for that it takes std's lock of `stderr`. No clause names the lock's word. The runtime's invariant (`rt.Inv`)
can say that it is free, if the runtime owns the lock's bytes. For a runtime that does not say it, a state where the lock is taken is allowed, and there one thread alone waits for ever.
No theorem here chooses such a runtime, or says that the parts can hold for a real library.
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
  cores : PerfCoresIn AtStop rt Sp tb
  drain : ∀ S', rt.budget ≤ S' → S' ≤ Sw → DrainSpec rt S' (tb + addrOf workerIdDtpoffLabel) off
  threads : SpawnExternal rt Sc Sl off A K Sw lib AtStop
  refused : IdExhaustedStops AtStop ∧ ∀ k, Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k → ∀ σ c P T m p wp,
    ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m →
      RefusedTwice k rt Sc σ c P tb off T m p wp A AtStop ∧ CreateFails k rt Sc σ c P tb off T m p wp A AtStop
  /-- The linker does not place `TOPOLOGY` at the address `0`, which the setup's code takes for "taken". -/
  topologyAt : addrOf topologyLabel ≠ 0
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
theorem topologyInit_of_cores (h : ListPlaced) (hC : PerfCoresIn AtStop rt Sp tb) (h0 : addrOf topologyLabel ≠ 0) (hS : Sp + 176 ≤ S) :
    TopologyInitSpec rt S tb := by
  obtain ⟨_, h1⟩ := poolAt h 17 rfl
  obtain ⟨_, h2⟩ := poolAt h 18 rfl
  exact (Topo.Init.topologyInit_in h1 h2 (onceCall_of_list h _) hC h0).spec.up hS

/-- **The runtime's contracts from the placed code and `RuntimeParts`.** -/
theorem RuntimeParts.contracts (P : RuntimeParts rt Sl Sc Sp Sw lib tb off A K) (h : ListPlaced) :
    RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨k, hk, hp⟩ := setupPlaced_of_list h
  exact runtimeContracts_of_library hk P.library P.roomLibrary P.roomSetup P.roomPool P.fits rfl
    (topologyInit_of_cores h P.cores P.topologyAt P.roomCores) P.drain P.roomWorker P.threads ⟨P.refused.1, P.refused.2 k hp⟩

end

#guard_axioms runtimeContracts_iff_once
#guard_axioms RuntimeParts.contracts

end ProverAsm.Contract.Prove.PlacedCode
