module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the Keccak tables (`Keccak.*`) at the read-only window

One `decide +kernel` per named list (`RoAt`), so that each kernel check stays small.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem ro_firstNonceTables : ∀ t ∈ Keccak.firstNonceTables, RoAt t := by decide +kernel

theorem ro_hashManyTables : ∀ t ∈ Keccak.hashManyTables, RoAt t := by decide +kernel

theorem ro_keccakFTables : ∀ t ∈ Keccak.keccakFTables, RoAt t := by decide +kernel

theorem ro_linearTables : ∀ t ∈ Keccak.linearTables, RoAt t := by decide +kernel

end ProverAsm.Witness.EntryImg

end
