import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Contract.Prove.ReadyState
import ProverX64V3Clmul.Hints.Contract
import ProverX64V3Clmul.Shim.C12.DlogRetained
import ProverAsm.Heavy

/-!
# C12.06: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.06.lean`, word for word, under its file's imports and
opens. It is `Deployment.C12.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (DlogTableAt GPowHdr TableMem)

/-- C12.06 · At any two views related by allowed late runtime activity and the real retained
pool, preserve the table represented at entry, not just the address of its header. The
separation from LateFree and runtime-owned bytes must come from the loaded-image/ownership
producer. This is a preservation component, not the first initialization proof. -/
def retainedDlogTableAcrossLate [Host] (rt : Runtime) (T : Nat) (wp : BitVec 64)
    (σ σ' : RtState) (m m' : MachineData) (h : Option GPowHdr) : Prop :=
  DlogTableAt σ m.dmem h →
  (∀ q, TableMem h q → ¬ LateFree σ wp T σ.tls q ∧ ¬ σ.own q) →
  Late rt T wp σ.tls σ m.dmem σ' m'.dmem →
  DlogTableAt σ' m'.dmem h

theorem retainedDlogTableAcrossLate_eq [Host] : Deployment.C12.Target.retainedDlogTableAcrossLate = Deployment.C12.retainedDlogTableAcrossLate := rfl

theorem retainedDlogTableAcrossLate_holds [Host] (rt : Runtime) (T : Nat) (wp : BitVec 64) (σ σ' : RtState) (m m' : MachineData) (h : Option GPowHdr) : Deployment.C12.Target.retainedDlogTableAcrossLate rt T wp σ σ' m m' h :=
  Deployment.C12.retainedDlogTableAcrossLate_holds rt T wp σ σ' m m' h

#guard_axioms retainedDlogTableAcrossLate_eq
#guard_axioms retainedDlogTableAcrossLate_holds

end Deployment.C12.Target
