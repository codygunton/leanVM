module

public import ProverAsm.Witness.PlaceCall.Lists
public import ProverAsm.Witness.PlaceCall.Facts
public import ProverAsm.Witness.PlaceCall.Df0
public import ProverAsm.Witness.PlaceCall.Df1
public import ProverAsm.Witness.PlaceCall.Df2
public import ProverAsm.Witness.PlaceCall.Df3
public import ProverAsm.Witness.PlaceCall.Df4
public import ProverAsm.Witness.PlaceCall.Df5
public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
public import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Heavy

/-!
# The premises on the code and the library, on one host

The host of `PlaceCall/All.lean` has all pinned functions, the data labels of a whole call and the model library. On it:

- `host_dfKept`: each step keeps the direction flag;
- `host_windows`: each label of `callLabels` has its window;
- `host_runtime`: all of the runtime's contracts, for a process that has its pool, from the contract of `TOPOLOGY`'s
  setup;
- `host_getenv`: `getenv` returns null.

`Lists.lean` has the placed lists, `CallHost.lean` the linked facts.

**What this does not show.** The library is a model: it is not glibc. The contract of `POOL`'s setup is empty for this
runtime (`Pinned/WithPool.lean`), and `drain` is run by one thread.
-/

namespace ProverAsm.Witness.CallCode

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.LibcWitness hiding host
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.LibHost
open ProverAsm.Witness.CallHost ProverAsm.Witness.CallLabels
open ProverAsm.Witness.PlaceCall.All ProverAsm.Witness.PlaceCall.Lists
open PlaceCall.Df0 PlaceCall.Df1 PlaceCall.Df2 PlaceCall.Df3 PlaceCall.Df4 PlaceCall.Df5

public section

/-! ## The direction flag -/

theorem cells_noDf : (Place.Cells.fns.all fun f ↦ f.code.all noDf) = true := by decide +kernel

theorem lib_noDf : lib.all noDf = true := by decide +kernel

theorem codes_noDf : (codes.all fun f ↦ f.code.all noDf) = true := by
  unfold codes functions
  simp only [List.all_append, Bool.and_true, cells_noDf,
    dfBus1, dfBus2, dfBus3, dfBus4, dfBus5, dfCommit1, dfExecute1, dfExecute2, dfExecute3, dfExecute4, dfExecute5, dfExecute6, dfField1, dfIsa1, dfKeccak1, dfKeccakGkr1, dfKeccakGkr2, dfKeccakGkr3, dfKeccakGkr4, dfKeccakGkr5, dfNtt1, dfNtt2, dfPool1, dfProve1, dfProve2, dfRuntime1, dfStd1, dfTranscript1, dfVerifier1, dfVerifier2, dfWhir1, dfWhir2, dfWhir3, dfWhir4, dfWhir5, dfWitness1, dfWitness2]

/-- **Each step of the host keeps the direction flag**: no directive of its program is `cld` or `std`. -/
theorem host_dfKept : @DfKept host := 
  dfKept_of_noDf host (show (placeProg codes callLabels ++ lib).all noDf = true from place_noDf codes_noDf lib_noDf)

/-! ## The library -/

attribute [local instance] host
attribute [local instance high] instLabelsOfHost

theorem host_windows : CallWindows := fun _ hl ↦ all_data hl

/-- **`getenv` returns null**, for each runtime and each stack. -/
theorem host_getenv (rt : Runtime) (S : Nat) : GetenvDbgProfSpec rt S := by
  obtain ⟨_, h⟩ := getenv_placed
  exact getenv_anyHost h rt S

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

#guard_axioms host_dfKept
#guard_axioms host_getenv
#guard_axioms host_runtime

end ProverAsm.Witness.CallCode
