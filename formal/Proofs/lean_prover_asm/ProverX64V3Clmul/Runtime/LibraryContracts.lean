module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Runtime.X64.Topology.All
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# The runtime's contracts from those of the C library (x86-64)

The end theorems take `RuntimeContracts`. Two of its parts are about pinned code: `TopologyInitSpec` and `PoolInitSpec`, the setups of `TOPOLOGY`
and `POOL` in a first call. Here both are proved, and the other parts are the C library's.

- **`LibraryContracts`**: the contracts of the C library and the kernel, and two named premises that are not proved (below);
- **`LibraryContracts.runtime`**: `RuntimeContracts` from it and the placed code;
- **`LibraryContracts.libDf`**: `bcmp` and the two setups return with the direction flag clear;
- **`LibraryContracts.prove`**: `ProveLibraryDf`, the form that the theorems from Prove's entry take.

## No circle

`LibraryContracts` does not hold what it is used for. Its fields `library`, `flag`, `kernel` and `threads` are contracts at labels of the C library, of `rustc`'s
`memcpy` and `memset` and of the kernel's calls, and at `threadStartLabel`, where a new thread starts. No field is about `topologyInitLabel` or `poolInitLabel`, the
entries of the two setups, or uses `TopologyInitSpec` or `PoolInitSpec`. The contract of `Once::call`, which both setups run in, is proved too
(`onceCall_spec`). The field `drain` is about pinned code that runs after the setup.

## A refused thread

The C library may refuse a thread. Then `POOL`'s setup is at an end of `PoolInitEnd`, with the call that failed as its cause, and nothing is said of what follows. By reading, the code prints a message and calls
`std::process::abort`.

**Open**, by name:

- `drain`: the pool's `drain` (`DrainSpec`);
- `threads.worker`: the start of a new thread, up to its wait or std's report that its thread-local key was refused (`WorkerStartSpec StartRefused`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced fmtPlaced)
open ProverAsm.Contract.Prove.EntryImage (ProveLibraryDf)
open ProverAsm.Statement.X64 (proverDirs)

@[expose] public section

/-- **What a C library has**: `stack`, the bytes of stack that each function needs at most; `kept`, the bytes that it keeps of a new thread's stack; its
thread attributes and keys; what is known of a call that is repeated; the open `/proc/self/mountinfo`; and the address of the thread's `errno`. -/
structure LibraryShape (rt : Runtime) where
  stack : Nat
  kept : Nat
  attrs : Attrs
  keys : PthreadKeys
  retries : Retries rt
  mounts : MountInfo rt
  errno : BitVec 64

/-- **The contracts of the C library and the kernel, and the premises on the threads**, for calls with `rt.budget` bytes of stack and workers with `Sw`. `tb`: the
thread's block of thread-local storage; `off`: the `@DTPOFF` of the scratch.

- `library`, `flag`, `kernel`, `threads`: each function that the prover and the two setups call; `threads` has the start of a new thread too;
- `drain`: a premise on pinned code, not proved;
- `fits`, `low`, `room`, `worker`: the sizes. `topology`, `pool`: neither static is at the address `0`. -/
structure LibraryContracts [Host] (rt : Runtime) (L : LibraryShape rt) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  library : LibraryAt rt L.stack tb
  /-- `bcmp` returns with the direction flag clear. -/
  flag : BcmpSpecDf L.stack
  kernel : SetupLibc L.retries L.mounts L.stack tb L.errno
  threads : SpawnExternal rt (L.stack + 400) L.stack off L.attrs L.keys Sw L.kept StartRefused
  drain : ∀ S, rt.budget ≤ S → S ≤ Sw → DrainSpec rt S (tb + addrOf workerIdDtpoffLabel) off
  fits : RuntimeFits rt rt.budget
  low : 16 ≤ L.stack
  room : L.stack + 2400 ≤ rt.budget
  worker : rt.budget ≤ Sw
  topology : addrOf topologyLabel ≠ 0
  pool : addrOf poolLabel ≠ 0

/-- **The stacks of a call of Prove**, the bounds of `ProveLibraryDf`: `S` bytes below Prove's frame, `Sw` for a worker, `So` for `execute_once`. -/
structure ProveStacks (rt : Runtime) (S Sw So : Nat) : Prop where
  build : rt.budget + 128448 ≤ S
  layout : 2 * rt.budget + 9936 ≤ S
  once : So + 1696 ≤ S
  worker : rt.budget + 51888 ≤ Sw

end

public section

variable [Host]

/-! ## The placed code of the two setups -/

private theorem at_dir (h : ListPlaced) (a b : Nat) {fs : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some fs)
    (hb : fs[b]? = some (l, F)) : ∃ k, NativeRustcX64.Placed F k :=
  h _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The code of `TOPOLOGY`'s setup** is in the list of the prover's functions. -/
theorem setupCode_of_list (h : ListPlaced) : SetupCode where
  init := at_dir h 8 17 rfl rfl
  closure := at_dir h 8 18 rfl rfl
  core := at_dir h 8 16 rfl rfl
  mount :=
    { find := at_dir h 10 12 rfl rfl
      openC := at_dir h 10 10 rfl rfl
      intr := at_dir h 10 32 rfl rfl
      reserve := at_dir h 10 50 rfl rfl
      grow := at_dir h 10 16 rfl rfl
      utf8 := at_dir h 4 2 rfl rfl
      trim := at_dir h 10 60 rfl rfl
      memchr := at_dir h 10 33 rfl rfl
      split := at_dir h 10 55 rfl rfl
      strip := at_dir h 10 42 rfl rfl
      starts := at_dir h 10 41 rfl rfl
      next := at_dir h 10 38 rfl rfl
      eq := at_dir h 10 37 rfl rfl
      asPath := at_dir h 10 35 rfl rfl
      parse := at_dir h 10 40 rfl rfl
      toVec := at_dir h 10 59 rfl rfl }
  format := fmtPlaced h
  alloc := at_dir h 4 42 rfl rfl
  once := at_dir h 4 27 rfl rfl
  keys := at_dir h 4 25 rfl rfl
  error := at_dir h 4 3 rfl rfl
  device := at_dir h 10 9 rfl rfl
  fromVec := at_dir h 10 3 rfl rfl
  cstrNew := at_dir h 10 4 rfl rfl
  cstrOpen := at_dir h 10 1 rfl rfl
  cstrStat := at_dir h 10 2 rfl rfl
  statx := at_dir h 10 61 rfl rfl
  metadata := at_dir h 10 28 rfl rfl
  kind := at_dir h 10 8 rfl rfl
  fsExists := at_dir h 10 27 rfl rfl
  capacity := at_dir h 10 0 rfl rfl
  probeRef := at_dir h 10 53 rfl rfl
  probeFile := at_dir h 10 52 rfl rfl
  toEnd := at_dir h 10 43 rfl rfl
  fileRead := at_dir h 10 11 rfl rfl
  readInner := at_dir h 10 44 rfl rfl
  quota := at_dir h 10 7 rfl rfl
  mount0 := at_dir h 10 5 rfl rfl
  mount1 := at_dir h 10 6 rfl rfl
  nextBack := at_dir h 10 39 rfl rfl
  boundary := at_dir h 10 34 rfl rfl
  pop := at_dir h 10 36 rfl rfl
  trim := at_dir h 11 43 rfl rfl
  hashOne := at_dir h 11 42 rfl rfl
  hashWrite := at_dir h 11 14 rfl rfl
  rehash := at_dir h 11 17 rfl rfl
  reserveUsize := at_dir h 11 2 rfl rfl
  growUsize := at_dir h 11 33 rfl rfl

/-- **The code of `POOL`'s setup** is in the list too. -/
theorem setupPlaced_of_list (h : ListPlaced) : ∃ k, SetupPlaced k := by
  obtain ⟨k, hk⟩ := at_dir h 8 12 rfl rfl
  exact ⟨k, at_dir h 8 11 rfl rfl, at_dir h 4 27 rfl rfl, hk,
    ⟨at_dir h 10 58 rfl rfl, at_dir h 10 3 rfl rfl, at_dir h 4 37 rfl rfl, at_dir h 10 45 rfl rfl, at_dir h 10 54 rfl rfl⟩, fmtPlaced h, at_dir h 10 29 rfl rfl⟩

/-! ## The contracts -/

variable {rt : Runtime} {L : LibraryShape rt} {Sw off : Nat} {tb : BitVec 64}

/-- **`TOPOLOGY`'s setup**, proved from the contracts of `sched_getaffinity`, `sysconf`, the file calls, the random bytes, the allocator and the memory functions. It returns with
the direction flag clear. -/
theorem LibraryContracts.topologySetup (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) : TopologyInitDfIn AtStop rt rt.budget tb := fun σ m hm ↦
  (topology_init_ends (setupCode_of_list h) C.kernel (by have := C.room; omega) C.topology σ m hm).mono fun _ ↦ Or.imp_right fun h ↦ ⟨h.1, h.1⟩

/-- **`POOL`'s setup**, proved from the contracts of the thread functions, the allocator and `memcpy`, and the premise `threads.worker` on a new thread's start: it returns with the pool ready, or it is at an end of
`PoolInitEnd`. The direction flag is clear at the return. -/
theorem LibraryContracts.poolSetup (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) : PoolInitEnds rt rt.budget tb off := by
  obtain ⟨_, ⟨_, hp0⟩, ⟨_, hp1⟩, hp⟩ := setupPlaced_of_list h
  have l1 := C.low
  have l2 := C.room
  exact (poolInitEnds_of_spawn hp0 hp1 hp C.pool C.threads (Nat.le_refl _) (by omega) C.library.malloc C.library.realloc (C.library.memalign.up (by omega)) C.library.memcpy C.library.cxa
    (C.library.tls.up (by omega)) C.library.plt).up (show L.stack + 400 + 896 ≤ rt.budget by omega)

/-- **The runtime's contracts from the C library's**: the setups of `TOPOLOGY` and `POOL` and `Once::call` are proved, for the placed code. -/
theorem LibraryContracts.runtime (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) :
    RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, -, ⟨_, hp1⟩, -⟩ := setupPlaced_of_list h
  have A := C.library.up (S' := rt.budget) (by have := C.room; omega)
  exact ⟨⟨C.fits, rfl, A.memcpy, A.memmove, A.memset, A.bcmp, A.malloc, A.calloc, A.realloc, A.memalign, A.free, A.futexWake, A.tls, A.plt, A.log10, A.cxa,
    topology_init_all (setupCode_of_list h) C.kernel (by have := C.room; omega) C.topology, (C.poolSetup h).spec, C.drain _ (Nat.le_refl _) C.worker, OnceWalk.onceCall_spec hp1⟩, C.drain, fun _ ↦ OnceWalk.onceCall_spec hp1⟩

/-- **`bcmp` and the two setups return with the direction flag clear.** -/
theorem LibraryContracts.libDf (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) : LibDf rt rt.budget tb off :=
  ⟨C.flag.up (by have := C.room; omega), C.topologySetup h, C.poolSetup h⟩

/-- **The library as the theorems from Prove's entry take it**: `ProveLibraryDf`, with its bounds on the stacks. -/
theorem LibraryContracts.prove {S So : Nat} (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) (hS : ProveStacks rt S Sw So) :
    ProveLibraryDf rt S Sw So tb (tb + addrOf workerIdDtpoffLabel) off :=
  ⟨C.runtime h, C.libDf h, hS.build, hS.layout, hS.once, hS.worker⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.topologySetup
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.poolSetup
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.runtime
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.libDf
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.prove
