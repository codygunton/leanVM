module

public import ProverAsm.Witness.EntryImg.Secs

/-!
# The joint witness: the bus and layout tables (`Bus.*`)

One `decide +kernel` per named list (`RoIn`), so that each kernel check stays small; a list that holds `FROBENIUS`'s
table is checked by its parts (`ro_frobeniusTables` evaluates no byte of it).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open ProverAsm.Statement ProverAsm.Statement.X64

theorem ro_balanceRodata : ∀ t ∈ Bus.balanceRodata, RoIn t := by decide +kernel

theorem ro_clmulRodata : ∀ t ∈ Bus.clmulRodata, RoIn t := by decide +kernel

theorem ro_flushesArithRodata : ∀ t ∈ Bus.flushesArithRodata, RoIn t := by decide +kernel

theorem ro_flushesRodata : ∀ t ∈ Bus.flushesRodata, RoIn t := by decide +kernel

theorem ro_layoutConsts : ∀ t ∈ Bus.layoutConsts, RoIn t := by decide +kernel

theorem ro_productsIntoRodata : ∀ t ∈ Bus.productsIntoRodata, RoIn t := by decide +kernel

theorem ro_productsRodata : ∀ t ∈ Bus.productsRodata, RoIn t := by decide +kernel

theorem ro_scaledTables : ∀ t ∈ Bus.scaledTables, RoIn t := by decide +kernel

theorem ro_squareRodata : ∀ t ∈ Bus.squareRodata, RoIn t := by decide +kernel

theorem ro_stateDerivedRodata : ∀ t ∈ Bus.stateDerivedRodata, RoIn t := by decide +kernel

theorem ro_tableRodata : ∀ t ∈ Bus.tableRodata, RoIn t := by
  unfold Bus.tableRodata
  rw [List.forall_mem_append]
  exact ⟨by decide +kernel, ro_frobeniusTables⟩

theorem ro_tablesRodata : ∀ t ∈ Bus.tablesRodata, RoIn t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
