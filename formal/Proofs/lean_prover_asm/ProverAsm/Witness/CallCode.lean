module

public import ProverAsm.Witness.Place.Lists
public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
import ProverAsm.Heavy

/-!
# The runtime's contracts on the host of all pinned functions, for a process that has its pool

`host_runtime`: all of the runtime's contracts hold on the host of `Place/All.lean`, from the contract of `TOPOLOGY`'s
setup.

**What this does not show.** The library is a witness's, not glibc. The contract of `POOL`'s setup is empty for this
runtime (`LibcWitness/Pinned/WithPool.lean`), and `drain` is run by one thread.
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
  exact runtime_withPool h1 lib_flags h2 h3 h4 h5 topology_wrap (host_fits h) hT Sw

end

#guard_axioms host_runtime

end ProverAsm.Witness.CallCode
