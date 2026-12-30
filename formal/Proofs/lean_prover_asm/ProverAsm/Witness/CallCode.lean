module

public import ProverAsm.Witness.Place.Lists
public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
public import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
import ProverAsm.Runtime.LibcWitness.Pinned.OpenStops
import ProverAsm.Heavy

/-!
# The runtime's contracts on the host of all pinned functions, for a process that has its pool

- `host_topology`: the contract of `TOPOLOGY`'s setup, from 1088 bytes of stack on;
- `host_runtime`: all of the runtime's contracts hold on the host of `Place/All.lean`, with no premise;
- `host_keys`: `HrkLibc`, the contracts for the random keys, from `syscall`'s.

**What this does not show.** The library is a witness's, not glibc. The contract of `POOL`'s setup is empty for this
runtime (`LibcWitness/Pinned/WithPool.lean`), and `drain` is run by one thread.
-/

namespace ProverAsm.Witness.CallCode

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.LibcWitness hiding host host_dfKept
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

/-! ## The placed functions -/

theorem once_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k :=
  isaFns_placed (ProverX64V3Clmul.Isa.OnceCall.entryLabel, _) (List.mem_of_getElem? (i := 27) rfl)

theorem drain_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code k :=
  poolFns_placed (ProverX64V3Clmul.Pool.ParallelDrain.entryLabel, _) (List.mem_of_getElem? (i := 10) rfl)

theorem setup_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code k :=
  poolFns_placed (ProverX64V3Clmul.Pool.TopologyTopologyClosure0.entryLabel, _) (List.mem_of_getElem? (i := 17) rfl)

theorem closure_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code k :=
  poolFns_placed (ProverX64V3Clmul.Pool.TopologyTopologyClosure02.entryLabel, _) (List.mem_of_getElem? (i := 18) rfl)

theorem cores_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.TopologyPerfCores.code k :=
  poolFns_placed (ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel, _) (List.mem_of_getElem? (i := 16) rfl)

theorem open_placed : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code k :=
  runtimeFns_placed (ProverX64V3Clmul.Runtime.FileOpenC.entryLabel, _) (List.mem_of_getElem? (i := 10) rfl)

/-! ## The contracts -/

/-- **The contract of `TOPOLOGY`'s setup**, from 1088 bytes of stack on. With `TOPOLOGY` fresh this host always stops: no
successful cold run follows from it. -/
theorem host_topology {B S : Nat} (hS : 1088 ≤ S) : TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memcpy_placed
  obtain ⟨_, h3⟩ := memset_placed
  obtain ⟨_, h4⟩ := once_placed
  obtain ⟨_, h5⟩ := setup_placed
  obtain ⟨_, h6⟩ := closure_placed
  obtain ⟨_, h7⟩ := cores_placed
  obtain ⟨_, h8⟩ := open_placed
  obtain ⟨_, h9⟩ := entropy_placed
  obtain ⟨_, h10⟩ := affinity_placed
  exact TopoStop.topologyInit_witness h1 lib_flags h2 h3 h4 h5 h6 h7 h8
    (fun m b hb hz ↦ open64_stops (placed_append (placed_append (placed_append h9).2).2).2 m b hb hz) h10 hS

/-- **All of the runtime's contracts on this host, for a process that has its pool**, with no premise. Warm calls only:
the contract of `POOL`'s setup is empty for this runtime. -/
theorem host_runtime {B S : Nat} (h : B ≤ S) (hS : 1088 ≤ S) (Sw off : Nat) :
    RuntimeContracts (pooled (wrt B)) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memcpy_placed
  obtain ⟨_, h3⟩ := memset_placed
  obtain ⟨_, h4⟩ := once_placed
  obtain ⟨_, h5⟩ := drain_placed
  exact runtime_withPool h1 lib_flags h2 h3 h4 h5 topology_wrap (host_fits h) (host_topology hS) Sw

/-- **The contracts of the five functions for the random keys**, from `syscall`'s: the library's `syscall` here is a lone
`ret`, which does not meet it. -/
theorem host_keys (B S : Nat) (hs : GetrandomSyscallSpec (againE (pooled (wrt B))) S bumpW seenE.syscall) :
    HrkLibc (againE (pooled (wrt B))) S bumpW seenE := by
  obtain ⟨_, h⟩ := entropy_placed
  exact hrkLibc_of host_dfKept h (ownsBump_pooled B) S hs

end

#guard_axioms host_topology
#guard_axioms host_runtime
#guard_axioms host_keys

end ProverAsm.Witness.CallCode
