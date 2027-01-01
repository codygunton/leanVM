module

public import ProverAsm.Runtime.X64.StageStop
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Contract.Sort.Specs
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# The build's stage: its calls that may fail and its callees

`buildStage cd ka` is the stage (`StageStop`) of `prove_execution`'s build, from directive 118 to 2656, at the
placement `cd` of `prove_execution` and `ka` of `__rust_alloc`:

- its `malloc`s (`buildMallocs`), each before a `raw_vec::handle_error` (`VecExit`);
- its `__rust_alloc` of the windows (915), which answers `0` when its own `malloc` or `posix_memalign` failed
  (`rustAllocStage`);
- its callees with their own named ends (`buildCallees`), each `SubSite.none` (ends `False`) until its row gives them.

It is the ready route's stage: the pool is ready and `TOPOLOGY` set at 118, so it never calls `TOPOLOGY`'s setup.

The directive numbers are those of the pinned code; a walk of the build checks each call.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The build's calls of `malloc` in `prove_execution`'s own code (118 to 2656), by directive: `g_powers`' buffer
(186), `split_stack`'s blocks (533 to 852). Each returns to the next directive. -/
def buildMallocs : List Nat :=
  [186, 533, 577, 609, 621, 639, 647, 654, 661, 668, 675, 682, 689, 696, 704, 711, 718, 725, 732, 739, 746, 753,
   760, 767, 774, 781, 788, 795, 802, 809, 816, 823, 852]

/-- **`__rust_alloc`'s calls that may fail**, placed at `ka`, for its call that returns to `ret`: `malloc` as a tail
call (directive 9, so its return is the caller's, `ret`), answering `0`; `posix_memalign` (directive 18, returning to
19), answering a code that is not `0` in EAX. Either way `__rust_alloc` answers `0` at `ret`. -/
def rustAllocStage [Host] (ka : Nat) (ret : Int64) : Stage where
  libs := [LibSite.c "malloc" ret (fun st ↦ st.pc = ret),
    ⟨"posix_memalign", Host.addrOf (ka + 19), fun v ↦ v.setWidth 32 ≠ 0, fun st ↦ st.pc = ret, fun _ _ ↦ True⟩]
  subs := []

/-- **`do_reserve_and_handle` of `split_stack`'s pairs** (882). Its failed allocations are inside `finish_grow`; no
row gives their causes yet, so its ends are `False`. -/
def reserveSub : SubSite := SubSite.none ProverAsm.Statement.RawVec.coreReserveSym

/-- **`ipnsort` of `split_stack`'s pairs** (7872): it has no stop. -/
def sortSub : SubSite := SubSite.none ProverAsm.Contract.Sort.ipnsortLabel

/-- **`block_lanes_into`** (1828). No row gives its ends yet. -/
def blockLanesSub : SubSite :=
  SubSite.none "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into"

/-- **The claims of a dispatch** (`drain`, at 271, 1107 and the later dispatches). With a pool (`T ≥ 2`) a claim runs
on a worker, where a failed allocation aborts the process (`handle_alloc_error`, no unwinding): the end is not a state
of the caller's run. Its ends are to be a thread-model end, as `PoolInitEnd.start`: a worker of the dispatch entered
at `c` stands at its named failed call. That definition comes with the claims' rows (the workers' runs of the
dispatch, lane B's thread model); until then the ends are `False`. On the caller's run (one thread) the claims are
calls of the caller's thread, and the same end definition names their failed calls. -/
def claimsSub : SubSite := SubSite.none drainLabel

/-- **`build`'s serial loop over the jobs** (the closure called at 2008). No row gives its ends yet. -/
def serialRunsSub : SubSite :=
  SubSite.none
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- **`build`'s serial closure** (2335). No row gives its ends yet. -/
def serialBuildSub : SubSite :=
  SubSite.none "_RNCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s0_0B9_"

/-- **The tables' `padding` functions** (the indirect call at 2075, one entry for each table's vtable): their failed
allocations are inside them. No row gives their ends yet. -/
def paddingSubs : List SubSite :=
  ProverAsm.Statement.Build.X64.tableVtables.map fun v ↦ SubSite.none v.padding

/-- **The build's callees with their ends.** The tables' other `dyn` calls (`n_committed_columns` at 2067, the fills
at 2112) have no stop of their own; they join the list when their rows give them ends. -/
def buildCallees : List SubSite :=
  [reserveSub, sortSub, blockLanesSub, claimsSub, serialRunsSub, serialBuildSub] ++ paddingSubs

/-- **The build's stage** at `prove_execution`'s placement `cd` and `__rust_alloc`'s `ka`: its `malloc`s and its
`__rust_alloc` (915, returning to 916), each before a `handle_error` (`VecExit`); its callees. After 1856 the
build's own code reaches no failed allocation: its stops there are its callees'. -/
def buildStage [Host] (cd ka : Nat) : Stage where
  libs := buildMallocs.map (fun d ↦ LibSite.c "malloc" (Host.addrOf (cd + (d + 1))) VecExit) ++
    [LibSite.through rustAllocLabel (Host.addrOf (cd + 916)) (rustAllocStage ka (Host.addrOf (cd + 916))) VecExit]
  subs := buildCallees

/-- A `malloc` of the build is a call of its stage. -/
theorem buildStage_malloc [Host] {cd ka d : Nat} (hd : d ∈ buildMallocs) :
    LibSite.c "malloc" (Host.addrOf (cd + (d + 1))) VecExit ∈ (buildStage cd ka).libs :=
  List.mem_append_left _ (List.mem_map_of_mem hd)

/-- A table's `padding` function is a callee of the build's stage. -/
theorem buildStage_padding [Host] {cd ka : Nat} {v} (hv : v ∈ ProverAsm.Statement.Build.X64.tableVtables) :
    SubSite.none v.padding ∈ (buildStage cd ka).subs :=
  List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)

/-- `__rust_alloc` of the windows is a call of the build's stage. -/
theorem buildStage_rustAlloc [Host] {cd ka : Nat} :
    LibSite.through rustAllocLabel (Host.addrOf (cd + 916)) (rustAllocStage ka (Host.addrOf (cd + 916))) VecExit ∈
      (buildStage cd ka).libs :=
  List.mem_append_right _ List.mem_cons_self

end

end ProverAsm.Runtime
