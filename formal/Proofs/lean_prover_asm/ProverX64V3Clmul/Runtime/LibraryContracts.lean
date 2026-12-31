module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Runtime.X64.PoolInit.Library
public import ProverAsm.Runtime.X64.Topology.All
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# The runtime's contracts from those of the C library (x86-64)

**These forms say nothing for a C library that can refuse a thread**: their premise `refusal` is false for it (see `RefusalEnds`). For a library that refuses no thread that premise asks only for the panic after the last thread id.

The end theorems take `RuntimeContracts`. Two of its parts are about pinned code: `TopologyInitSpec` and `PoolInitSpec`, the setups of `TOPOLOGY`
and `POOL` in a first call. Here both are proved, and the other parts are the C library's.

- **`LibraryContracts`**: the contracts of the C library and the kernel, and four named premises that are not proved (below);
- **`LibraryContracts.runtime`**: `RuntimeContracts` from it and the placed code;
- **`LibraryContracts.prove`**: `ProveLibrary`, the form that the theorems from Prove's entry take.

## No circle

`LibraryContracts` does not hold what it is used for. Its fields `library`, `kernel` and `threads` are contracts at labels of the C library, of `rustc`'s
`memcpy` and `memset` and of the kernel's calls, and at `threadStartLabel`, where a new thread starts. No field is about `topologyInitLabel` or `poolInitLabel`, the
entries of the two setups, or uses `TopologyInitSpec` or `PoolInitSpec`. The contract of `Once::call`, which both setups run in, is proved too
(`onceCall_spec`). The fields `refusal` and `drain` are about pinned code: `refusal` starts at places inside the closure of `POOL`'s setup, after a call
that failed, and gives a stop, not a return; `drain` starts after the setup.

**Open**, by name:

- `drain`: the pool's `drain` (`DrainSpec`);
- `threads.worker`: the start of a new thread, up to its wait or a stop entry (`WorkerStartSpec`);
- `refusal`: after a refused thread, or with no thread id left, the pinned code comes to a stop entry (`RefusalEnds`). It is false for a library that can refuse a thread;
- `df`, in `kernel`: each function returns with the direction flag clear (`DfKept`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced fmtPlaced)
open ProverAsm.Contract.Prove.EntryImage (ProveLibrary)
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

/-- **After a refusal in `POOL`'s setup the pinned code comes to a stop entry**, a premise that is not proved. For a library that refuses no thread its part `thread` holds (`RefusalEnds.of_takes`),
as it is asked only where a possible run made a call of `pthread_create`, or the second one of `pthread_attr_setstacksize`, that returned an error. **For a library that can refuse a thread it
is false**, and a theorem with it then says nothing: it is asked for each memory with `ClosurePre` and `SpawnReady`, and these do not have the closure's vtable, which the closure's drop calls through, nor a free `stderr`.
`poolAbort_ends` follows this code to `std::process::abort` from an entry that has both. `ids`: with no thread id left the panic of `ThreadId` stops. -/
structure RefusalEnds [Host] (rt : Runtime) (S off : Nat) (tb : BitVec 64) (A : Attrs) : Prop where
  ids : IdExhaustedStops AtStop
  thread : ∀ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k → ∀ σ c P T m p wp, ClosurePre rt S σ c P T m → SpawnReady S σ c P tb m →
    RefusedTwiceBy k rt S σ c P tb off T m p wp A AtStop ∧ CreateFailsBy k rt S σ c P tb off T m p wp A AtStop

/-- **The contracts of the C library and the kernel, and the premises on the threads**, for calls with `rt.budget` bytes of stack and workers with `Sw`. `tb`: the
thread's block of thread-local storage; `off`: the `@DTPOFF` of the scratch.

- `library`, `kernel`, `threads`: each function that the prover and the two setups call; `threads` has the start of a new thread too;
- `refusal`, `drain`: premises on pinned code, not proved;
- `fits`, `low`, `room`, `worker`: the sizes. `topology`: `TOPOLOGY` is not at the address `0`. -/
structure LibraryContracts [Host] (rt : Runtime) (L : LibraryShape rt) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  library : LibraryAt rt L.stack tb
  kernel : SetupLibc L.retries L.mounts L.stack tb L.errno
  threads : SpawnExternal rt (L.stack + 400) L.stack off L.attrs L.keys Sw L.kept AtStop
  refusal : RefusalEnds rt (L.stack + 400) off tb L.attrs
  drain : ∀ S, rt.budget ≤ S → S ≤ Sw → DrainSpec rt S (tb + addrOf workerIdDtpoffLabel) off
  fits : RuntimeFits rt rt.budget
  low : 16 ≤ L.stack
  room : L.stack + 2400 ≤ rt.budget
  worker : rt.budget ≤ Sw
  topology : addrOf topologyLabel ≠ 0

/-- **The stacks of a call of Prove**, the bounds of `ProveLibrary`: `S` bytes below Prove's frame, `Sw` for a worker, `So` for `execute_once`. -/
structure ProveStacks (rt : Runtime) (S Sw So : Nat) : Prop where
  build : rt.budget + 128448 ≤ S
  layout : 2 * rt.budget + 9936 ≤ S
  once : So + 1696 ≤ S
  worker : rt.budget + 51888 ≤ Sw

end

public section

variable [Host]

/-- **From a library that refuses no thread**: no possible run makes one of the two calls with an error as its result. -/
theorem RefusalEnds.of_takes {rt : Runtime} {S off : Nat} {tb : BitVec 64} {A : Attrs} (hids : IdExhaustedStops AtStop)
    (h : ∀ l ∈ ["pthread_create", "pthread_attr_setstacksize"], ∀ e st, ¬ CallRefused AtStop l e st) : RefusalEnds rt S off tb A where
  ids := hids
  thread := fun _ _ _ _ _ _ _ _ _ _ _ ↦
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ↦ absurd hc (h _ (by simp) _ _), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ↦ absurd hc (h _ (by simp) _ _)⟩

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

/-- **`TOPOLOGY`'s setup**, proved from the contracts of `sched_getaffinity`, `sysconf`, the file calls, the random bytes, the allocator and the memory functions. -/
theorem LibraryContracts.topologySetup (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) : TopologyInitSpec rt rt.budget tb :=
  topology_init_all (setupCode_of_list h) C.kernel (by have := C.room; omega) C.topology

/-- **`POOL`'s setup**, proved from the contracts of the thread functions, the allocator and `memcpy`, and the premises `threads.worker` and `refusal`. -/
theorem LibraryContracts.poolSetup (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) : PoolInitSpec rt rt.budget tb off := by
  obtain ⟨k, ⟨_, hp0⟩, ⟨_, hp1⟩, hp⟩ := setupPlaced_of_list h
  have l1 := C.low
  have l2 := C.room
  have A := C.library.up (S' := L.stack + 400) (by omega)
  have key : PoolInitSpec rt (initStack (L.stack + 400)) tb off := fun σ T m hm ↦ by
    obtain rfl : σ.tls 0 = tb := hm.2.1
    have hT : 1 ≤ T := hm.2.2.2.2.1.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
    have at_ : PoolInitSpecAt rt (initStack (L.stack + 400)) (σ.tls 0) off T := by
      rcases Nat.lt_or_ge T 2 with hT2 | hT2
      · obtain rfl : T = 1 := by omega
        exact poolInit_one hp0 hp.closure (OnceWalk.onceCall_spec hp1) A.malloc A.memalign
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hm
        exact poolInit_many hp0 hp.closure (OnceWalk.onceCall_spec hp1) A.malloc A.memalign A.tls A.plt
          (spawnTurn_by hp C.threads (fun _ ↦ AllocStop.atStop) (fun _ h ↦ h) ⟨C.refusal.ids, sites_stop hp.closure, C.refusal.thread k hp.closure⟩ (Nat.le_refl _) (by omega)
            C.library.malloc C.library.realloc C.library.memcpy C.library.cxa (h15 hT2).1) hT2
    exact (at_ σ m hm).mono fun _ h' ↦ h'.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩
  exact key.up (show L.stack + 400 + 896 ≤ rt.budget by omega)

/-- **The runtime's contracts from the C library's**: the setups of `TOPOLOGY` and `POOL` and `Once::call` are proved, for the placed code. -/
theorem LibraryContracts.runtime (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) :
    RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, -, ⟨_, hp1⟩, -⟩ := setupPlaced_of_list h
  have A := C.library.up (S' := rt.budget) (by have := C.room; omega)
  exact ⟨⟨C.fits, rfl, A.memcpy, A.memmove, A.memset, A.bcmp, A.malloc, A.calloc, A.realloc, A.memalign, A.free, A.futexWake, A.tls, A.plt, A.log10, A.cxa,
    C.topologySetup h, C.poolSetup h, C.drain _ (Nat.le_refl _) C.worker, OnceWalk.onceCall_spec hp1⟩, C.drain, fun _ ↦ OnceWalk.onceCall_spec hp1⟩

/-- **The library as the theorems from Prove's entry take it**: `ProveLibrary`, with its bounds on the stacks. -/
theorem LibraryContracts.prove {S So : Nat} (C : LibraryContracts rt L Sw tb off) (h : ListPlaced) (hS : ProveStacks rt S Sw So) :
    ProveLibrary rt S Sw So tb (tb + addrOf workerIdDtpoffLabel) off :=
  ⟨C.runtime h, C.kernel.df, hS.build, hS.layout, hS.once, hS.worker⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.RefusalEnds.of_takes
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.topologySetup
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.poolSetup
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.runtime
#guard_axioms ProverX64V3Clmul.DispKit.LibraryContracts.prove
