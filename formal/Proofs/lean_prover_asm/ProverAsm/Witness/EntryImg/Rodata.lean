module

public import ProverAsm.Witness.EntryImg.RoBus
public import ProverAsm.Witness.EntryImg.RoBuild
public import ProverAsm.Witness.EntryImg.RoCommit
public import ProverAsm.Witness.EntryImg.RoKeccak
public import ProverAsm.Witness.EntryImg.RoConst

/-!
# `EntryImg`'s witness: every read-only table at the read-only window

`proverRodata`'s lists, each proved in its own module.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-- Every read-only table is at the read-only window: each of `proverRodata`'s lists by its own module. -/
theorem rodata_at : ∀ t ∈ proverRodata, RoAt t := by
  intro t ht
  rw [proverRodata, List.mem_eraseDups] at ht
  revert t
  rw [List.forall_mem_flatten]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ro_balanceRodata, ro_blockLanesTables, ro_buildTables, ro_calleeTables, ro_clmulRodata, ro_commitTables, ro_firstNonceTables, ro_flushesArithRodata, ro_flushesRodata, ro_foldRowsTables, ro_hashManyTables, ro_keccakFTables, ro_keccakPaddingTables, ro_keccakWindowsTables, ro_layoutConsts, ro_linearTables, ro_oodTables, ro_openTables, ro_productsIntoRodata, ro_productsRodata, ro_recTables, ro_runLayersTables, ro_runRodata, ro_squareRodata, ro_standardTables, ro_stateDerivedRodata, ro_tableFillTables, ro_tableRodata, ro_tablesRodata, ro_transformTables, ro_twiddleTables, ro_unwrittenCellTables, ro_proverConstants, ro_proverRelroTargets⟩

end ProverAsm.Witness.EntryImg

end
