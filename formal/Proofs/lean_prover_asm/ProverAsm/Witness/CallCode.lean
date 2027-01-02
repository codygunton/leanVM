module

public import ProverAsm.Witness.Place.Lists
public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
import ProverAsm.Runtime.LibcWitness.Pinned.OpenStops
import ProverAsm.Runtime.LibcWitness.Pinned.Parts
import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
import ProverAsm.Heavy

/-!
# The runtime's contracts on the host of all pinned functions, for a process that has its pool

- `host_runtime`: all of the runtime's contracts hold on the host of `Place/All.lean`, from the contract of `TOPOLOGY`'s
  setup;
- `host_topology`: that contract holds on this host, from 1088 bytes of stack on;
- `host_runtime_at`: so from there on the runtime's contracts need no contract as a premise.

**What this does not show.** The library is a witness's, not glibc. The contract of `POOL`'s setup is empty for this
runtime (`LibcWitness/Pinned/WithPool.lean`), and `drain` is run by one thread. With `TOPOLOGY` fresh this host always
stops, so no cold run that succeeds follows.
-/

namespace ProverAsm.Witness.CallCode

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.LibcWitness hiding host
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Lists

public section

attribute [local instance] host
attribute [local instance high] instLabelsOfHost

theorem topology_wrap : NoWrap (addrOf topologyLabel) topoBytes := by
  have h := lib_near (l := topologyLabel) (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib_size labels_ok labels_len
    (by
      rw [progLabels_append]
      exact List.mem_append_left _ (labels_data (L := callLabels) (by decide +kernel)))
  have h1 : (addrOf topologyLabel).toNat < 2 ^ 31 := h
  have h2 : topoBytes = 20 := rfl
  unfold NoWrap
  omega

/-- **All of the runtime's contracts on this host, for a process that has its pool**, from the contract of `TOPOLOGY`'s
setup. Warm calls only: the contract of `POOL`'s setup is empty for this runtime. -/
theorem host_runtime {B S : Nat} (h : B ≤ S) (hT : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase)) (Sw off : Nat) :
    RuntimeContracts (pooled (wrt B)) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memcpy_placed
  obtain ⟨_, h3⟩ := memset_placed
  obtain ⟨_, h4⟩ := list_placed (ProverX64V3Clmul.Isa.OnceCall.entryLabel, ProverX64V3Clmul.Isa.OnceCall.code)
    (List.mem_flatten.2 ⟨ProverAsm.Statement.X64.isaFns, by simp [ProverAsm.Statement.X64.proverDirs],
      List.mem_of_getElem? (i := 27) rfl⟩)
  obtain ⟨_, h5⟩ := list_placed (ProverX64V3Clmul.Pool.ParallelDrain.entryLabel, ProverX64V3Clmul.Pool.ParallelDrain.code)
    (List.mem_flatten.2 ⟨ProverAsm.Statement.X64.poolFns, by simp [ProverAsm.Statement.X64.proverDirs],
      List.mem_of_getElem? (i := 10) rfl⟩)
  exact runtime_withPool h1 lib_flags h2 h3 h4 h5 trivial topology_wrap (host_fits h) hT Sw

/-- **The contract of `TOPOLOGY`'s setup holds on this host**, from 1088 bytes of stack on. With `TOPOLOGY` fresh the
setup always stops here, which the contract allows. -/
theorem host_topology {B S : Nat} (hS : 1088 ≤ S) : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memcpy_placed
  obtain ⟨_, h3⟩ := memset_placed
  obtain ⟨_, h4⟩ := isaFns_placed (ProverX64V3Clmul.Isa.OnceCall.entryLabel, ProverX64V3Clmul.Isa.OnceCall.code)
    (List.mem_of_getElem? (i := 27) rfl)
  obtain ⟨_, h5⟩ := poolFns_placed (ProverX64V3Clmul.Pool.TopologyTopologyClosure0.entryLabel,
    ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code) (List.mem_of_getElem? (i := 17) rfl)
  obtain ⟨_, h6⟩ := poolFns_placed (ProverX64V3Clmul.Pool.TopologyTopologyClosure02.entryLabel,
    ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code) (List.mem_of_getElem? (i := 18) rfl)
  obtain ⟨_, h7⟩ := poolFns_placed (ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel,
    ProverX64V3Clmul.Pool.TopologyPerfCores.code) (List.mem_of_getElem? (i := 16) rfl)
  obtain ⟨_, h8⟩ := runtimeFns_placed (ProverX64V3Clmul.Runtime.FileOpenC.entryLabel,
    ProverX64V3Clmul.Runtime.FileOpenC.code) (List.mem_of_getElem? (i := 10) rfl)
  obtain ⟨_, h9⟩ := entropy_placed
  obtain ⟨_, h10⟩ := affinity_placed
  exact TopoStop.topologyInit_witness h1 lib_flags h2 h3 h4 h5 h6 h7 h8
    (fun m b hb hz ↦ open64_stops (placed_append (placed_append (placed_append h9).2).2).2 m b hb hz) h10 hS

/-- **All of the runtime's contracts on this host, for a process that has its pool**, from 1088 bytes of stack on.
Warm calls only: the contract of `POOL`'s setup is empty for this runtime. -/
theorem host_runtime_at {B S : Nat} (h : B ≤ S) (hS : 1088 ≤ S) (Sw off : Nat) :
    RuntimeContracts (pooled (wrt B)) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  host_runtime h (host_topology hS) Sw off

end

#guard_axioms host_runtime
#guard_axioms host_topology
#guard_axioms host_runtime_at

end ProverAsm.Witness.CallCode
