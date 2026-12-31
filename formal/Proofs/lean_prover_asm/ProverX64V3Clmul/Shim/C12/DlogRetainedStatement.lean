module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Contract.Prove.ReadyState
public import ProverX64V3Clmul.Hints.Contract

namespace Deployment.C12

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (DlogTableAt GPowHdr TableMem)

@[expose] public section

/-!
C12.06 · Sources: Runtime/{Basic,Setup,Tls}.lean, Contract/Prove/{LoadedImage,ReadyState}.lean.
Use ProverAsm.Contract.Prove.EntryImage.LoadedImage.ready for the conditional cold
projection, not as evidence of P.03. The loader must supply the actual prover TLS
module and direct/PLT/relaxed resolution; LoadedImage's current TLSLD predicate only
records offset zero. No relaxation is modeled by an invented tls_index word.
-/

/-- C12.06 · TLSLD call route: augment the current loader projection with the actual module
word for the consumed TLSLD sites, and tie the stored offsets/scratch cell to a particular
thread. The linked instance, actual module number and thread state must be supplied jointly.
Open: relaxed-form production, worker call-cut transport and both entries' real loaded instance.
-/
def tlsLdRuntimeImageAt [Host] (I : Image) (σ : RtState) (worker off moduleId S : Nat)
    (m : MachineData) : Prop :=
  LoaderAt I off m →
  0 < moduleId ∧ σ.tls worker ≠ 0 ∧
  (∀ l ∈ I.tls, WordAt m.dmem (addrOf l) 8 moduleId ∧
    WordAt m.dmem (addrOf l + 8#64) 8 0) ∧
  GotSlots σ m.dmem ∧ PltJmp "__tls_get_addr" ∧ OnceErrnoSlot S m ∧
  (∃ line, ScratchAt m.dmem (scratchCell (σ.tls worker) off) line ∧
    (0 < line.2 → lineBlock line ∈ σ.live) ∧
    ∀ q, InScratch (scratchCell (σ.tls worker) off) line q → ¬ σ.own q) ∧ HoleUnmapped m.dmem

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

end

end Deployment.C12
