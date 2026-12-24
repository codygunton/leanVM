module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the build tables (`Build.X64.*`) at the read-only window

One `decide +kernel` per named list (`RoAt`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem ro_blockLanesTables : ∀ t ∈ Build.X64.blockLanesTables, RoAt t := by decide +kernel

theorem ro_buildTables : ∀ t ∈ Build.X64.buildTables, RoAt t := by decide +kernel

theorem ro_keccakPaddingTables : ∀ t ∈ Build.X64.keccakPaddingTables, RoAt t := by decide +kernel

theorem ro_keccakWindowsTables : ∀ t ∈ Build.X64.keccakWindowsTables, RoAt t := by decide +kernel

theorem ro_runRodata : ∀ t ∈ Build.X64.runRodata, RoAt t := by decide +kernel

theorem ro_tableFillTables : ∀ t ∈ Build.X64.tableFillTables, RoAt t := by decide +kernel

theorem ro_unwrittenCellTables : ∀ t ∈ Build.X64.unwrittenCellTables, RoAt t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
