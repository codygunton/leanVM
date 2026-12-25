module

public import ProverAsm.Witness.EntryImg.Secs

/-!
# The joint witness: the commitment and WHIR tables (`Commit.X64.*`, `Whir.X64.*`)

One `decide +kernel` per named list (`RoIn`), so that each kernel check stays small; a list that holds `FROBENIUS`'s
table is checked by its parts (`ro_frobeniusTables` evaluates no byte of it).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open ProverAsm.Statement ProverAsm.Statement.X64

theorem ro_calleeTables : ∀ t ∈ Whir.X64.calleeTables, RoIn t := by
  unfold Whir.X64.calleeTables
  rw [List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, ro_frobeniusTables⟩

theorem ro_foldRowsTables : ∀ t ∈ Whir.X64.foldRowsTables, RoIn t := by decide +kernel

theorem ro_oodTables : ∀ t ∈ Commit.X64.oodTables, RoIn t := by decide +kernel

theorem ro_openTables : ∀ t ∈ Whir.X64.openTables, RoIn t := by decide +kernel

theorem ro_recTables : ∀ t ∈ Whir.X64.recTables, RoIn t := by decide +kernel

theorem ro_runLayersTables : ∀ t ∈ Commit.X64.runLayersTables, RoIn t := by decide +kernel

theorem ro_standardTables : ∀ t ∈ Commit.X64.standardTables, RoIn t := by
  unfold Commit.X64.standardTables
  rw [List.forall_mem_append]
  exact ⟨by decide +kernel, ro_frobeniusTables⟩

theorem ro_transformTables : ∀ t ∈ Commit.X64.transformTables, RoIn t := by decide +kernel

theorem ro_twiddleTables : ∀ t ∈ Commit.X64.twiddleTables, RoIn t := by decide +kernel

theorem ro_commitTables : ∀ t ∈ Commit.X64.commitTables, RoIn t := by
  unfold Commit.X64.commitTables
  rw [List.forall_mem_append, List.forall_mem_append]
  exact ⟨⟨ro_standardTables, ro_transformTables⟩, by decide +kernel⟩

end ProverAsm.Witness.EntryImg

end
