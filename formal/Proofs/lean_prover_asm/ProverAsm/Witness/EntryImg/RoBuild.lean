module

public import ProverAsm.Witness.EntryImg.Secs

/-!
# The joint witness: the build tables (`Build.X64.*`)

One `decide +kernel` per named list (`RoIn`), so that each kernel check stays small; a list that holds `FROBENIUS`'s
table is checked by its parts (`ro_frobeniusTables` evaluates no byte of it).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open ProverAsm.Statement ProverAsm.Statement.X64

theorem ro_blockLanesTables : ∀ t ∈ Build.X64.blockLanesTables, RoIn t := by decide +kernel

theorem ro_buildTables : ∀ t ∈ Build.X64.buildTables, RoIn t := by decide +kernel

theorem ro_keccakPaddingTables : ∀ t ∈ Build.X64.keccakPaddingTables, RoIn t := by decide +kernel

theorem ro_keccakWindowsTables : ∀ t ∈ Build.X64.keccakWindowsTables, RoIn t := by decide +kernel

theorem ro_layoutOfTables : ∀ t ∈ Build.X64.layoutOfTables, RoIn t := by decide +kernel

theorem ro_runRodata : ∀ t ∈ Build.X64.runRodata, RoIn t := by decide +kernel

theorem ro_tableFillTables : ∀ t ∈ Build.X64.tableFillTables, RoIn t := by
  unfold Build.X64.tableFillTables
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, ro_frobeniusTables⟩, ro_keccakWindowsTables⟩

theorem ro_unwrittenCellTables : ∀ t ∈ Build.X64.unwrittenCellTables, RoIn t := by decide +kernel

theorem ro_weightsOfTables : ∀ t ∈ Build.X64.weightsOfTables, RoIn t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
