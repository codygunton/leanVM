import ProverAsm.Contract.Bus.Rows.Kit
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Runtime.LibcWitness.Threads.Cold
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Heavy

/-!
# The bus's premises on the code and the library, on one host

**`bus_library`**: on `ColdLib.host2`, the host of all pinned functions of the package, the model library meets `BusCalls` with 1312 bytes for the library and a worker's stack of 70048, which is enough for the
largest job of the leaves. It is the library of `cold_holds`, with a larger stack for the workers.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.ColdLib ProverAsm.Witness.EntryProve

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`BusCalls` holds**, for each place `off` of the scratch. -/
theorem bus_library (off : Nat) : BusCalls (wrt 1312) 1312 70048 tbP (tbP + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨k, hp⟩ := cold_placed
  have hR := (cold_contracts_at hp current2 topology_wrap2 pool_ne2 (Sl := 0) (lib := 0) (Sc := 416) (B := 1312) (Sw := 70048) (by decide) (by decide) (by decide) (by decide) rfl
    (fun rt hb ↦ ⟨by omega, by decide⟩) off).2.1
  exact ⟨list2, more2, hR, .of_contracts dfKept2 hR, by decide⟩

#guard_axioms bus_library

end ProverAsm.Witness.TwoState
