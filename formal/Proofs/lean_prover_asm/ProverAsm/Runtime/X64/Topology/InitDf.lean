module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Contract
import ProverAsm.Heavy

/-!
# `TOPOLOGY`'s setup, with the direction flag clear at the return

`TopologyInitSpec` has the flag clear at the entry and says nothing of it at the return. The next call of the C library asks
for it. `TopologyInitDfIn` states it. `topologyInit_df` (`Top/Init.lean`) proves it of the placed code, from the contracts of
`Once::call` and of `perf_cores`, which state the flag.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- **`TOPOLOGY`'s setup with its stops in `Stp`, and the direction flag clear at the return**: `TopologyInitIn`, clause for
clause, and `m'.df = false`. -/
def TopologyInitDfIn [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStopIn Stp (Kraken.label! topologyInitLabel)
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
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T m'.dmem ∧ T < 2 ^ 64 ∧ HoleKept m m' ∧ NewFromRt σ σ' m ∧ StdUsable (σ.tls 0) m'.dmem ∧ RandomStatics m'.dmem ∧
      m'.df = false)

end

public section

/-- It gives the contract without the flag. -/
theorem TopologyInitDfIn.init [Host] {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} {tb : BitVec 64}
    (h : TopologyInitDfIn Stp rt S tb) : TopologyInitIn Stp rt S tb := fun σ m hm ↦
  (h σ m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, _⟩ ↦
    ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v⟩

end

#guard_axioms TopologyInitDfIn.init

end ProverAsm.Runtime.Topo
