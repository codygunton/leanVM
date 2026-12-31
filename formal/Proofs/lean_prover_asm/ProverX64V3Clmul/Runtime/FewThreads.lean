module

public import ProverAsm.Runtime.X64.PoolInit.Named
public import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverAsm.Heavy

/-!
# `POOL`'s setup in a run with a bounded count of threads (x86-64)

`POOL`'s setup asks for an array of one entry for each thread. The array is too large for the address space from `threadCap = 384307168202282326` threads on, and then the setup panics
(`CapacityEnd`).

The count is `TOPOLOGY`'s, and only `TOPOLOGY`'s own setup writes it: the answer of `parallel::topology::perf_cores`. That code has no bound of its own. If `sched_getaffinity` succeeds, the
count is at most the 1024 bits of the mask; if not, it is what the system answers to `sysconf(_SC_NPROCESSORS_ONLN)`, any positive number. So the bound is a premise on the system.

- **`FewThreads s0`**: at each call of `POOL`'s setup that a possible run from `s0` makes, `TOPOLOGY` holds a count below `threadCap`. It speaks of all possible runs from `s0`, and only of those calls;
- **`poolInitIn_few`**: with it, the setup's ends on the possible runs from `s0` are those of `FewEnd`: no capacity overflow. For the calls that no such run makes the contract says nothing (`OrUnmet`),
  and `SetupStopOf.met` takes that case away from each end of the run.

**Open**: `FewThreads`. A supplier needs a bound in the contracts of `sysconf` and `perf_cores`, and that the count stays from `TOPOLOGY`'s setup, or from the entry, to the call. The other premises
are those of `poolInitIn_named`, and that the setup's stack fits in the library's (`hb`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

@[expose] public section

variable [Host]

/-- **Each possible run from `s0` calls `POOL`'s setup only with fewer than `threadCap` threads.** -/
def FewThreads (s0 : MachineState) : Prop :=
  ∀ (m : MachineData) (T : Nat), Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩ → TopologyAt T m.dmem → T < threadCap

/-- **An end in `E`, or a state that no possible run from `s0` comes to.** -/
def OrUnmet (E : MachineState → Prop) (s0 st : MachineState) : Prop := E st ∨ ¬ Runs Host.exe s0 st

end

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 s st : MachineState} {E Et Ep : MachineState → Prop} {e : Int64} {P : MachineData → Prop}
  {Q : MachineData → MachineData → Prop}

/-- At most `2 ^ 58` threads are few. -/
theorem fewThreads_of_le (h : ∀ m T, Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩ → TopologyAt T m.dmem → T ≤ 2 ^ 58) : FewThreads s0 :=
  fun m T hr ht ↦ Nat.lt_of_le_of_lt (h m T hr ht) (by decide)

/-- A run from `s0` comes to an end inside a call. -/
theorem EndsIn.runs (h : EndsIn E e P Q s st) : Runs Host.exe s st := by
  obtain ⟨-, m, -, h1, h2⟩ := h
  exact h1.trans (h2.mono fun _ h ↦ h.elim)

/-- **From `s` each run ends in a state that a run from `s0` comes to.** `h0`: a run from `s0` comes to `s`. -/
theorem EndsIn.met (h0 : Runs Host.exe s0 s) (h : EndsIn (OrUnmet E s0) e P Q s st) : EndsIn E e P Q s st :=
  ⟨h.1.resolve_right fun hn ↦ hn (h0.trans h.runs), h.2⟩

/-- **The same for the ends inside the two setups.** -/
theorem SetupStopOf.met (h : SetupStopOf Et (OrUnmet Ep s0) rt tb off s0 st) : SetupStopOf Et Ep rt tb off s0 st :=
  h.imp_right fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.met (.refl s0)⟩

variable {Sc S0 k k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat} {W : MachineState → Prop}

/-- **`POOL`'s setup in a run with few threads**: it returns, or it is at a failed allocation, at a refusal of the C library or at an end of a worker's start. `hfew`: the bound on the threads. `hb`:
the setup's stack fits in the library's. -/
theorem poolInitIn_few (hfew : FewThreads s0) (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (FewEnd k W) s0) rt rt.budget tb off := by
  refine PoolInitIn.up (S := initStack Sc) (fun σ T m hm ↦ ?_) hb
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
  · exact (poolInit_few hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt (hfew m T hr hm.2.2.2.2.1) σ m hm).mono fun _ h ↦ h.imp_right .inl
  · exact .done _ (.inr (.inr hr))

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.fewThreads_of_le
#guard_axioms ProverX64V3Clmul.DispKit.SetupStopOf.met
#guard_axioms ProverX64V3Clmul.DispKit.poolInitIn_few
