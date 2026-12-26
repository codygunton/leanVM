module

public import ProverAsm.Runtime.X64.Topology.Contract
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The contract of `parallel::topology::perf_cores`

`perf_cores` counts the threads to use: the CPUs the process may run on, the cgroup's quota, one CPU per physical core.
Its contract says of the count only that it is positive and below `2 ^ 32`. What the files under `/proc` and `/sys` hold
does not matter to that, nor to the function's safety.

The entry's facts are those of `TOPOLOGY`'s setup (`TopoKeys`), which calls it. It writes `OS_FUNCTIONS`, the thread's
`KEYS`, `try_statx`'s state byte and what `hashmap_random_keys` writes (`CoreWrites`), and every block it takes is its
own: it may leak one, but it takes none of its caller's.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `parallel::topology::perf_cores`. -/
def perfCoresLabel : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology10perf_cores"

/-- **What `perf_cores` writes** besides the runtime's memory and its stack. -/
def CoreWrites [Kraken.Labels] (tb : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (Kraken.label! hrkOsFunctions).toBitVec 8 p ∨ InRange (keysCell tb) 8 p ∨ InRange (addrOf statxStateLabel) 1 p ∨
    (¬ WordAt m.dmem (keysCell tb + 16#64) 1 1 ∧
      (InRange (keysCell tb) keysBytes p ∨ ∃ r ∈ hrkWrites, InRange r.1 r.2 p))

/-- **`perf_cores()`**, on the thread whose block of thread-local storage is at `tb`: RAX is a count from `1` to
`2 ^ 32 - 1`. -/
def PerfCoresSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! perfCoresLabel) (fun m ↦ CallPre rt S σ m ∧ TopoKeys S σ tb m)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (CoreWrites tb m) [] [] m m' ∧ 1 ≤ (reg m' .rax).toNat ∧
      (reg m' .rax).toNat < 2 ^ 32 ∧ (RandomStatics m.dmem → RandomStatics m'.dmem))

end

end ProverAsm.Runtime.Topo
