module

public import ProverAsm.Runtime.X64.PoolInitRun
public import ProverAsm.Runtime.X64.Topology.All
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverX64V3Clmul.Runtime.PoolSetupEnds

/-!
# The two setups in a first call, from their placed code to their named ends (x86-64)

- **`coldTopology_ends`**: `TOPOLOGY`'s setup, called while `TOPOLOGY` is not initialized (`ColdTopology`), returns with a thread count `T` below `2 ^ 32` and `TopoInitPost`, or it is at one of the six entries of `topoStops`;
  `topoStop_off`: and at none of the other 36.
- **`coldTopology_ends_named`**: the same, where the memory and the kernel's ranges of CPUs are not too large. Each end names the call that reached it (`TopoCall`), and `capacity_overflow` is no end (`topoEnd_off`).
- **`coldPool_ends`**: `POOL`'s setup, called while `POOL` is not initialized, returns with the pool ready for the first dispatch (`PoolReady`) and with each worker's thread record in the runtime's memory (`ThreadRec`), or it is at a
  failed allocation, at a refused thread, at an end of a new thread's start, or at `abort` for want of memory for a destructor's record (`PoolSetupEnd`).

Both take the placed code and the contracts of the C library's functions. Neither says that a call returns: it says where each run of the call ends.

The bound on `T` is a premise on the runs of the call. The code takes the count from `sched_getaffinity`, or from `sysconf`, whose result may be any word; so no contract here gives it.

A worker's record has two cases. `CURRENT` is not `0`: the thread has set it, and it holds the record's address plus `16`. `CURRENT` is `0`: the thread is pending, and its start block is the runtime's. A thread may run
before the setup returns, so a worker that has not published its handle can have either.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The entry of `TOPOLOGY`'s setup in a first call**, with `S` bytes of stack, the runtime at `σ` and the dispatcher's thread-local storage at `tb`: the clauses of `TopologyInitSpec`'s precondition, with `TOPOLOGY` not
initialized (its `Once` word is the image's `3`). -/
structure ColdTopology [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  main : σ.tls 0 = tb
  mapped : Mapped m.dmem (addrOf topologyLabel) 24
  noWrap : NoWrap (addrOf topologyLabel) 24
  off : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p
  got : GotApart (addrOf topologyLabel) 24
  fresh : WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3
  statics : StaticsReady S σ (topoStatics (σ.tls 0)) (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) m
  kept : StaticsReady S σ (topoKeptStatics (σ.tls 0)) (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics (σ.tls 0)) p) m
  std : StdUsable (σ.tls 0) m.dmem
  vtable : OnceVtable S σ topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) m
  random : RandomInit S σ m
  image : TopoImage S σ (σ.tls 0) m
  errno : OnceErrnoSlot S m
  errnoOff : Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8

/-- **No state of a run from `s0` has a range of `2 ^ 61` bytes of data memory.** It holds for each x86-64 process: its addresses are below `2 ^ 56`. -/
def SmallMemory [Host] (s0 : MachineState) : Prop := ∀ st, Runs Host.exe s0 st → ¬ BigRange st.data.dmem

/-- **The kernel's list of CPUs has no range of `2 ^ 56` CPUs or more**, at the calls that a larger one can reach in a run from `s0`. -/
def SmallCpuRanges [Host] (s0 : MachineState) : Prop := ∀ st, Runs Host.exe s0 st → ∀ c ∈ cpuCalls, c.At st → ¬ BigCpuRange st.data

/-- **No run from `s0` makes a topology of `2 ^ 32` threads or more.** -/
def FewTopology [Host] (s0 : MachineState) : Prop := ∀ st T, Runs Host.exe s0 st → TopologyAt T st.data.dmem → T < 2 ^ 32

end

public section

/-- **A stop of `TOPOLOGY`'s setup is at none of the other 36 stop entries**, where the 42 have different addresses (`stops_injAll_of_layout`). -/
theorem topoStop_off [Host] {st : MachineState} (hi : ProverAsm.Runtime.X64.StopsInjAll) (h : TopoStop st) : ∀ l ∈ stopEntries, l ∉ topoStops → st.pc ≠ Kraken.label! l := by
  intro l hl hn e
  obtain ⟨s, hs, e'⟩ := h.entry
  exact hn (hi s (topoStops_sub s hs) l hl (e.symm.trans e') ▸ hs)

variable [Host] {rt : Runtime} {tb e : BitVec 64} {σ : RtState} {m : MachineData}

/-- **`TOPOLOGY`'s setup in a first call returns with fewer than `2 ^ 32` threads, or it is at a named end (`TopologyInitEnd`), its stops those of `TopoStop`.** Premises: the placed code (`SetupCode`), the C library and the kernel (`SetupLibc`), `2400` bytes of stack
besides the library's `Sc`, `TOPOLOGY` not at address `0`, few processors (`hfew`), and the entry. -/
theorem coldTopology_ends {S Sc : Nat} (hC : SetupCode) (hL : SetupLibc rt Sc tb e) (hS : 2400 + Sc ≤ S) (ht0 : addrOf topologyLabel ≠ 0)
    (hfew : FewTopology ⟨m, Kraken.label! topologyInitLabel⟩) (hm : ColdTopology rt S tb σ m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m st.data σ' T ∧ T < 2 ^ 32 ∧ workerBytes * T + 8 ≤ 2 ^ 63) ∧ st.data.df = false) ∨ TopologyInitEnd TopoStop st) ⟨m, Kraken.label! topologyInitLabel⟩ := by
  refine eventually_tied ((topology_init_ends hC hL hS ht0 σ m ⟨hm.rt, hm.main, hm.mapped, hm.noWrap, hm.off, hm.got, .inl hm.fresh, hm.statics, hm.kept, hm.std, hm.vtable, hm.random, hm.image, hm.errno, hm.errnoOff,
    hm.df, hm.align⟩).mono fun st h ↦ ?_)
  rcases h with ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, w⟩ | h
  · by_cases hr : Runs Host.exe ⟨m, Kraken.label! topologyInitLabel⟩ st
    · have hT := hfew st T hr d
      refine .inl ⟨h1, h2, ⟨σ', T, ⟨?_, b, c, d, e, f, g, u, v⟩, hT, ?_⟩, w⟩
      · rw [hm.main] at a
        exact a
      · unfold workerBytes
        omega
    · exact .inr (.inr hr)
  · exact .inr (.inl h)

/-- **A named end of `TOPOLOGY`'s setup is at none of the other 37 stop entries**, `capacity_overflow` among them. -/
theorem topoEnd_off {st : MachineState} (hi : ProverAsm.Runtime.X64.StopsInjAll) (h : TopoEnd st) : ∀ l ∈ stopEntries, l ∉ topoEnds → st.pc ≠ Kraken.label! l := by
  intro l hl hn e
  obtain ⟨s, hs, e'⟩ := h.entry
  exact hn (hi s (topoEnds_sub s hs) l hl (e.symm.trans e') ▸ hs)

/-- **`TOPOLOGY`'s setup in a first call returns with fewer than `2 ^ 32` threads, or it is at a named end** (`TopologyInitEnd TopoEnd`). A stop is the call that it has just made, with the return address in the placed code. Beside the premises of
`coldTopology_ends`: the memory (`hmem`) and the ranges of the kernel's list of CPUs (`hcpu`) are not too large. So each call of `raw_vec::handle_error` is for a failed allocation, and no size is too large. -/
theorem coldTopology_ends_named {S Sc : Nat} (hC : SetupCode) (hL : SetupLibc rt Sc tb e) (hS : 2400 + Sc ≤ S) (ht0 : addrOf topologyLabel ≠ 0)
    (hfew : FewTopology ⟨m, Kraken.label! topologyInitLabel⟩) (hmem : SmallMemory ⟨m, Kraken.label! topologyInitLabel⟩) (hcpu : SmallCpuRanges ⟨m, Kraken.label! topologyInitLabel⟩)
    (hm : ColdTopology rt S tb σ m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m st.data σ' T ∧ T < 2 ^ 32 ∧ workerBytes * T + 8 ≤ 2 ^ 63) ∧ st.data.df = false) ∨ TopologyInitEnd TopoEnd st) ⟨m, Kraken.label! topologyInitLabel⟩ :=
  eventually_tied ((coldTopology_ends hC hL hS ht0 hfew hm).mono fun st h ↦ by
    by_cases hr : Runs Host.exe ⟨m, Kraken.label! topologyInitLabel⟩ st
    · exact h.imp_right fun h ↦ .inl (h.imp (·.real (hmem st hr) (hcpu st hr)))
    · exact .inr (.inr hr))

/-- **`POOL`'s setup in a first call returns with the pool ready, or it is at a named end.** Beside the premises of `poolSetup_ends`, on the runs of this call: the entry (`PoolInitPre`, `ColdPool`), and `hcur`, that the runtime's
law on the threads' records speaks of the pinned code's `CURRENT` (`RuntimeFits`). -/
theorem coldPool_ends {T Sc S0 off k k0 k1 : Nat} {cell : BitVec 64} {line : BitVec 64 × Nat} {W : MachineState → Prop} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}
    (hpre : PoolInitPre rt rt.budget σ T tb off m) (hc : ColdPool rt.budget σ T tb cell off line m) (hcur : rt.current = addrOf currentDtpoffLabel)
    (hfew : ProcessorsFew ⟨m, Kraken.label! poolInitLabel⟩) (hids : IdsLeft ⟨m, Kraken.label! poolInitLabel⟩) (hattr : AttrsTaken ⟨m, Kraken.label! poolInitLabel⟩) (hb : initStack Sc ≤ rt.budget)
    (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ' p wp, PoolSetUp rt rt.budget σ σ' T tb p wp off m st.data ∧ PoolReady σ' T p wp cell (setUpScratches σ' off line) st.data.dmem ∧
        ∀ i, 0 < i → i < T → ThreadRec (addrOf currentDtpoffLabel) σ' st.data.dmem i) ∧ st.data.df = false) ∨
      PoolSetupEnd k W ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩ :=
  eventually_tied ((poolSetup_ends hfew hids hattr hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt σ T m hpre).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, ⟨σ', p, wp, hq⟩, h3⟩ ↦
    have hs := hq.setUp hpre.2.1
    ⟨h1, h2, ⟨σ', p, wp, hs, poolReady_of_init hc hs, fun i h0 hi ↦ hcur ▸ rt.inv_rec _ _ hs.post.2.1 i h0 (hs.threads i h0 hi)⟩, h3⟩)

#guard_axioms topoStop_off
#guard_axioms coldTopology_ends
#guard_axioms topoEnd_off
#guard_axioms coldTopology_ends_named
#guard_axioms coldPool_ends

end

end ProverX64V3Clmul.DispKit
