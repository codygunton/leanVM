module

public import ProverAsm.Runtime.LibcWitness.Threads.Parts
public import ProverAsm.Witness.ColdLibFacts
public import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Heavy

/-!
# One host meets `RuntimeParts` and `ListPlaced` (x86-64)

`parts_hold`, with no premise but a bound on two sizes: on `ColdLib.host2` each function of the statement's list is placed and `RuntimeParts` holds. So the premises of
`RuntimeParts.contracts` do not contradict each other. No cold start succeeds on this host (`Threads.cold_contracts`).
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceHost ProverAsm.Witness.Place.All
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced RuntimeParts)

public section

/-- `TOPOLOGY` is not at the address `0` on this host. -/
theorem topology_ne2 : @addrOf (@instLabelsOfHost host2) topologyLabel ≠ 0 := by
  rw [show @addrOf (@instLabelsOfHost host2) topologyLabel = _ from lib_data _ _ _ labels2 (by decide +kernel)]
  decide +kernel

/-- **The placed code and the parts hold together on one host.** -/
theorem parts_hold {Sl lib : Nat} (hl : Sl + lib + 53664 ≤ 2097152) (off : Nat) : @ListPlaced host2 ∧
    ∃ Sc B Sw, B + 51888 ≤ Sw ∧
      @RuntimeParts host2 (wrt B) Sl Sc (832 + 80 + Sl) Sw lib (BitVec.ofNat 64 tlsBase) off refAttrs noKeys := by
  obtain ⟨k, hp⟩ := cold_placed
  obtain ⟨Sc, B, Sw, -, h1, h2⟩ := @cold_parts host2 k hp current2 topology_wrap2 topology_ne2 Sl lib hl off
  exact ⟨list2, Sc, B, Sw, h1, h2⟩

end

#guard_axioms parts_hold

end ProverAsm.Witness.ColdLib
