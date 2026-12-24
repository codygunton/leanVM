module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the bus and layout tables (`Bus.*`) at the read-only window

One `decide +kernel` per named list (`RoAt`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem ro_balanceRodata : ∀ t ∈ Bus.balanceRodata, RoAt t := by decide +kernel

theorem ro_clmulRodata : ∀ t ∈ Bus.clmulRodata, RoAt t := by decide +kernel

theorem ro_flushesArithRodata : ∀ t ∈ Bus.flushesArithRodata, RoAt t := by decide +kernel

theorem ro_flushesRodata : ∀ t ∈ Bus.flushesRodata, RoAt t := by decide +kernel

theorem ro_layoutConsts : ∀ t ∈ Bus.layoutConsts, RoAt t := by decide +kernel

theorem ro_productsIntoRodata : ∀ t ∈ Bus.productsIntoRodata, RoAt t := by decide +kernel

theorem ro_productsRodata : ∀ t ∈ Bus.productsRodata, RoAt t := by decide +kernel

theorem ro_squareRodata : ∀ t ∈ Bus.squareRodata, RoAt t := by decide +kernel

theorem ro_stateDerivedRodata : ∀ t ∈ Bus.stateDerivedRodata, RoAt t := by decide +kernel

theorem ro_tableRodata : ∀ t ∈ Bus.tableRodata, RoAt t := by decide +kernel

theorem ro_tablesRodata : ∀ t ∈ Bus.tablesRodata, RoAt t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
