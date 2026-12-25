module

public import ProverAsm.Witness.EntryImg.Secs

/-!
# The joint witness: the Keccak tables (`Keccak.*`, `KeccakGkr.*`)

One `decide +kernel` per named list (`RoIn`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open ProverAsm.Statement ProverAsm.Statement.X64

theorem ro_firstNonceTables : ∀ t ∈ Keccak.firstNonceTables, RoIn t := by decide +kernel

theorem ro_hashManyTables : ∀ t ∈ Keccak.hashManyTables, RoIn t := by decide +kernel

theorem ro_keccakFTables : ∀ t ∈ Keccak.keccakFTables, RoIn t := by decide +kernel

theorem ro_linearTables : ∀ t ∈ Keccak.linearTables, RoIn t := by decide +kernel

theorem ro_proveLayerTables : ∀ t ∈ KeccakGkr.proveLayerTables, RoIn t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
