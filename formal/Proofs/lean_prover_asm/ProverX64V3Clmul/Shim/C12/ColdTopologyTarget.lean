import ProverX64V3Clmul.Runtime.ColdSetups
import ProverAsm.Heavy

/-!
# C12.07: `TOPOLOGY`'s setup in a first call

`coldTopologyReturn` is the statement that `coldTopology_ends` proves. `ProverAsm.Witness.StopRun.topology_premises_stops_early` shows its premises together, in a run that stops at its first allocation.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

/-- **C12.07: `TOPOLOGY`'s setup, called while `TOPOLOGY` is not initialized, returns with a thread count `T` below `2 ^ 32`, or it is at a named end.** On its return `TOPOLOGY` holds `T`, and the workers' array for `T` threads has a valid size.

**Premises.** The placed code (`SetupCode`), the C library and the kernel (`SetupLibc`), and a place of `TOPOLOGY` other than the address `0`. That no run of this call makes a topology of `2 ^ 32` threads or more is a premise too (`FewTopology`): the code can take the count
from `sysconf`, which may return any number.

**The named ends** (`TopologyInitEnd TopoStop`): a stop; a request to the system that gets no answer, or for ever an answer that asks for the same request again; a search of the mounts that reads for ever; or a cgroup mount whose path has no name. -/
def coldTopologyReturn : Prop :=
  ∀ [Host] {rt : Runtime} {tb e : BitVec 64} {σ : RtState} {m : MachineData} {S Sc : Nat},
    SetupCode → SetupLibc rt Sc tb e → 2400 + Sc ≤ S → addrOf topologyLabel ≠ 0 →
    FewTopology ⟨m, Kraken.label! topologyInitLabel⟩ → ColdTopology rt S tb σ m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ' T, TopoInitPost rt S (InStatics (topoStatics tb)) σ m st.data σ' T ∧ T < 2 ^ 32 ∧ workerBytes * T + 8 ≤ 2 ^ 63) ∧ st.data.df = false) ∨ TopologyInitEnd TopoStop st)
      ⟨m, Kraken.label! topologyInitLabel⟩

theorem coldTopologyReturn_holds : Deployment.C12.Target.coldTopologyReturn := fun {_ _ _ _ _ _ _ _} hC hL hS ht hf hm ↦ coldTopology_ends hC hL hS ht hf hm

end

#guard_axioms coldTopologyReturn_holds

end Deployment.C12.Target
