module

public import Bridge.ProverAsm.StatementX64.Image
public import Bridge.Elf.ElfWitness

/-!
# The joint witness: the read-only tables, each label once

`proverRodata` lists a label several times where several contracts state its table. `roSecs` keeps each label once,
the first time `rawRodata` lists it (`dedup`, on the labels' numbers `labelKey`; `FROBENIUS`'s table first, so that no
check evaluates its 6144 bytes). `RoIn t`: `roSecs`' table of `t`'s label is `t`'s bytes. The modules `Ro*.lean` check
`RoIn` on each list that `proverRodata` is made of, so two contracts that state one label state the same bytes
(`Rodata.lean`, `rodata_mem`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Statement ProverAsm.Statement.X64

/-- The tables whose label's number is not in `seen`, each label the first time. -/
def dedup : List Nat → List (Label × List UInt8) → List (Label × List UInt8)
  | _, [] => []
  | seen, t :: ts =>
    if seen.elem (labelKey t.1) then dedup seen ts else t :: dedup (labelKey t.1 :: seen) ts

/-- The lists `proverRodata` is made of, one after another. -/
def rawRodata : List (Label × List UInt8) := List.flatten [
    Bus.balanceRodata,
    Build.X64.blockLanesTables,
    Build.X64.buildTables,
    Whir.X64.calleeTables,
    Bus.clmulRodata,
    Commit.X64.commitTables,
    Keccak.firstNonceTables,
    Bus.flushesArithRodata,
    Bus.flushesRodata,
    Whir.X64.foldRowsTables,
    Keccak.hashManyTables,
    Keccak.keccakFTables,
    Build.X64.keccakPaddingTables,
    Build.X64.keccakWindowsTables,
    Bus.layoutConsts,
    Build.X64.layoutOfTables,
    Keccak.linearTables,
    Commit.X64.oodTables,
    Whir.X64.openTables,
    Bus.productsIntoRodata,
    Bus.productsRodata,
    KeccakGkr.proveLayerTables,
    Whir.X64.recTables,
    Commit.X64.runLayersTables,
    Build.X64.runRodata,
    Bus.scaledTables,
    Bus.squareRodata,
    Commit.X64.standardTables,
    Bus.stateDerivedRodata,
    Build.X64.tableFillTables,
    Bus.tableRodata,
    Bus.tablesRodata,
    Commit.X64.transformTables,
    Commit.X64.twiddleTables,
    Build.X64.unwrittenCellTables,
    Build.X64.weightsOfTables,
    proverConstants,
    proverRelroTargets]

/-- **The read-only tables**, each label once. -/
def roSecs : List (Label × List UInt8) :=
  (Commit.X64.frobeniusLabel, Commit.X64.frobeniusBytes) ::
    dedup [labelKey Commit.X64.frobeniusLabel] rawRodata

/-- The bytes of the first table whose label's number is `k`. -/
def lookupKey (k : Nat) : List (Label × List UInt8) → Option (List UInt8)
  | [] => none
  | t :: ts => if labelKey t.1 == k then some t.2 else lookupKey k ts

/-- `roSecs`' table of `t`'s label is `t`'s bytes. -/
abbrev RoIn (t : Label × List UInt8) : Prop := lookupKey (labelKey t.1) roSecs = some t.2

theorem mem_of_lookup : ∀ {l : List (Label × List UInt8)} {t : Label × List UInt8},
    lookupKey (labelKey t.1) l = some t.2 → t ∈ l
  | [], _, h => by simp [lookupKey] at h
  | s :: l, t, h => by
    unfold lookupKey at h
    split at h
    · rename_i hk
      have h1 : s.1 = t.1 := labelKey_inj (by simpa using hk)
      have h2 : s.2 = t.2 := Option.some.inj h
      rw [show t = s from Prod.ext h1.symm h2.symm]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookupKey_cons_self (t : Label × List UInt8) (l : List (Label × List UInt8)) :
    lookupKey (labelKey t.1) (t :: l) = some t.2 := by
  unfold lookupKey
  exact ite_eq_left (beq_self_eq_true _)

theorem ro_frobeniusTables : ∀ t ∈ Commit.X64.frobeniusTables, RoIn t := by
  intro t ht
  obtain rfl := List.mem_singleton.1 ht
  exact lookupKey_cons_self _ _

/-- There are at most `1024` tables, so that they fit the read-only window (`roAddr`). -/
theorem roSecs_length : roSecs.length ≤ 1024 := by decide +kernel

/-- Each fits its place (`roAddr`). -/
theorem roSecs_size : ∀ t ∈ roSecs, t.2.length ≤ 0x4000 := by decide +kernel

end ProverAsm.Witness.EntryImg

end
