module

public import Bridge.ProverAsm.StatementX64.Rodata

/-!
# The pinned read-only tables, as the lists they are made of

`proverRodata` is the lists below with each label once (`List.eraseDups`); `proverRelroLocals` is the last two. The kernel need not evaluate `eraseDups`:
a table of the pinned tables is in one of these lists (`pinned_sub`), and a test on each list serves.
-/

namespace ProverAsm.P02CertSrc

open ProverAsm.Statement ProverAsm.Statement.X64

@[expose] public section

/-- The lists of `proverRodata`. -/
def rodataLists : List (List (Label × List UInt8)) := [
    Bus.balanceRodata, Build.X64.blockLanesTables, Build.X64.buildTables, Whir.X64.calleeTables, Bus.clmulRodata, Commit.X64.commitTablesAll,
    Keccak.firstNonceTables, Bus.flushesArithRodata, Bus.flushesRodata, Whir.X64.foldRowsTables, Keccak.hashManyTables, Keccak.keccakFTables,
    Build.X64.keccakPaddingTables, Build.X64.keccakWindowsTables, Bus.layoutConsts, Build.X64.layoutOfTables, Keccak.linearTables, Commit.X64.oodTables,
    Whir.X64.openTables, Bus.productsIntoRodata, Bus.productsRodata, KeccakGkr.proveLayerTables, Whir.X64.recTables, Commit.X64.runLayersTables,
    Build.X64.runRodata, Bus.scaledTables, Bus.squareRodata, Commit.X64.standardTables, Bus.stateDerivedRodata, Build.X64.tableFillTables,
    Bus.tableRodata, Bus.tablesRodataAll, Commit.X64.transformTables, Commit.X64.twiddleTables, Build.X64.unwrittenCellTables,
    Build.X64.weightsOfTables, proverConstants, proverRelroTargets]

/-- The lists of `proverRodata` and `proverRelroLocals`. -/
def rawLists : List (List (Label × List UInt8)) := rodataLists ++ [proverRelroLocals0, proverRelroLocals1]

theorem rodata_eq : proverRodata = List.eraseDups (List.flatten rodataLists) := rfl

/-- **A pinned table is in one of the lists.** -/
theorem pinned_sub {t : Label × List UInt8} (h : t ∈ proverRodata ++ proverRelroLocals) : ∃ l ∈ rawLists, t ∈ l := by
  rcases List.mem_append.mp h with h | h
  · rw [rodata_eq] at h
    obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp (List.mem_eraseDups.mp h)
    exact ⟨l, List.mem_append_left _ hl, ht⟩
  · unfold proverRelroLocals at h
    obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp h
    exact ⟨l, List.mem_append_right _ hl, ht⟩

end

end ProverAsm.P02CertSrc
