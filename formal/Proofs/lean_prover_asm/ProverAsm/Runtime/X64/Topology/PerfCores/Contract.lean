module

public import ProverAsm.Runtime.X64.Hrk.Kit
public import ProverAsm.Runtime.X64.Topology.Effect
public import ProverAsm.Runtime.X64.Topology.Premises

/-!
# The contract of `parallel::topology::perf_cores`

`perf_cores` counts the threads to use: the CPUs the process may run on, the cgroup's quota, one CPU per physical core.
Its contract says of the count only that it is positive. What the files under `/proc` and `/sys` hold
does not matter to that, nor to the function's safety.

The entry's facts are those of `TOPOLOGY`'s setup (`TopoKeys`), which calls it. It writes `OS_FUNCTIONS`, the thread's
`KEYS`, `try_statx`'s state byte and what `hashmap_random_keys` writes (`CoreWrites`), and every block it takes is its
own: it may leak one, but it takes none of its caller's. Its run ends in a return, or at a state in a set `Stp`, which a user of the contract chooses.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `parallel::topology::perf_cores`. -/
def perfCoresLabel : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology10perf_cores"

/-- **What `perf_cores` writes** besides the runtime's memory and its stack. -/
def CoreWrites [Kraken.Labels] (tb : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (Kraken.label! hrkOsFunctions).toBitVec 8 p ∨ InRange (hashKeysCell tb) 8 p ∨ InRange (addrOf statxStateLabel) 1 p ∨
    (¬ WordAt m.dmem (hashKeysCell tb + 16#64) 1 1 ∧
      (InRange (hashKeysCell tb) keysBytes p ∨ ∃ r ∈ hrkWrites, InRange r.1 r.2 p))

/-- **`perf_cores()`**, on the thread whose block of thread-local storage is at `tb`: RAX is a count of at least
`1`; or a stop in `Stp`. -/
def PerfCoresIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOr Stp (Kraken.label! perfCoresLabel) (fun m ↦ CallPre rt S σ m ∧ TopoKeys S σ tb m)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (CoreWrites tb m) [] [] m m' ∧ 1 ≤ (reg m' .rax).toNat ∧
      (reg m' .rax).toNat < 2 ^ 64 ∧ (RandomStatics m.dmem → RandomStatics m'.dmem))

/-- **`TOPOLOGY`'s setup with its stops in `Stp`**: the trusted `TopologyInitSpec`, clause for clause, but for the stops. -/
def TopologyInitIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOr Stp (Kraken.label! topologyInitLabel)
    (fun m ↦ RtPre rt S σ m ∧ σ.tls 0 = tb ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p) ∧
      GotApart (addrOf topologyLabel) 24 ∧
      (WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem) ∧
      StaticsReady S σ (topoStatics (σ.tls 0))
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) m ∧
      StaticsReady S σ (topoKeptStatics (σ.tls 0))
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m ∧ StdUsable (σ.tls 0) m.dmem ∧
      OnceVtable S σ topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) m ∧ RandomInit S σ m ∧ TopoImage S σ (σ.tls 0) m ∧
      OnceErrnoSlot S m ∧ Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8)
    (fun m m' ↦ ∃ σ' T, RtPost rt S σ σ'
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T m'.dmem ∧ T < 2 ^ 64 ∧ HoleKept m m' ∧ NewFromRt σ σ' m ∧ StdUsable (σ.tls 0) m'.dmem ∧ RandomStatics m'.dmem)

end

public section

/-- It gives the trusted contract, if each state in `Stp` is one of its ends. -/
theorem TopologyInitIn.spec [Host] {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} {tb : BitVec 64} (hE : ∀ st, Stp st → TopologyInitEnd AtStop rt st) (h : TopologyInitIn Stp rt S tb) : TopologyInitSpec rt S tb :=
  fun σ m hm ↦ (h σ m hm).mono fun _ h ↦ h.imp_right (hE _)

end

end ProverAsm.Runtime.Topo
