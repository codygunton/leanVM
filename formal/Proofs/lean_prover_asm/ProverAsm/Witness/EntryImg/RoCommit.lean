module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the commitment and WHIR tables (`Commit.X64.*`, `Whir.X64.*`) at the read-only window

One `decide +kernel` per named list (`RoAt`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem ro_calleeTables : ∀ t ∈ Whir.X64.calleeTables, RoAt t := by decide +kernel

theorem ro_commitTables : ∀ t ∈ Commit.X64.commitTables, RoAt t := by decide +kernel

theorem ro_foldRowsTables : ∀ t ∈ Whir.X64.foldRowsTables, RoAt t := by decide +kernel

theorem ro_oodTables : ∀ t ∈ Commit.X64.oodTables, RoAt t := by decide +kernel

theorem ro_openTables : ∀ t ∈ Whir.X64.openTables, RoAt t := by decide +kernel

theorem ro_recTables : ∀ t ∈ Whir.X64.recTables, RoAt t := by decide +kernel

theorem ro_runLayersTables : ∀ t ∈ Commit.X64.runLayersTables, RoAt t := by decide +kernel

theorem ro_standardTables : ∀ t ∈ Commit.X64.standardTables, RoAt t := by decide +kernel

theorem ro_transformTables : ∀ t ∈ Commit.X64.transformTables, RoAt t := by decide +kernel

theorem ro_twiddleTables : ∀ t ∈ Commit.X64.twiddleTables, RoAt t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
