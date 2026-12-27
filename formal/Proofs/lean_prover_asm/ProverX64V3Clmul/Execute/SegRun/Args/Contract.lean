module

public import ProverX64V3Clmul.Execute.SegRun.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import ProverAsm.Model.HashTable.Rehash
public import ProverX64V3Clmul.Execute.SegRun.HashTableSeg

/-!
# The seeds' table and the read-only data of `Prediction::args` (x86-64)

`SeedTableAt`: the `HashMap<u32, Cell>` that `Prediction::args(&self, k)` (`segments.rs:99`) returns for iteration `k`, a `RawTable` with the
zero-sized `Fold` hasher. `argsConsts`: the 16-byte constants that the function reads.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Prediction Arg predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

@[expose] public section

/-- hashbrown's `RawTable<(u32, Cell)>`'s block for a table of `mask + 1` buckets at `ctrl`: the
40-byte buckets below the control bytes, the control bytes and the trailing group. -/
def cellTableBlock (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (40 * (mask + 1)), 40 * (mask + 1) + mask + 1 + 16)

/-- A seeds' bucket's entry: the key (`u32`) at `0`, the cell at `8`; the padding unknown. -/
def seedEntryAt (d : DataMem) (b : BitVec 64) (k : Nat) (c : Cell) : Prop :=
  WordAt d b 4 k ∧ CellAt d (b + 8#64) c

/-- **The seeds' table at `a` holds `mp`**: the generic `RawTable<(u32, Cell)>` `t`, 40-byte
buckets, holding `mp` under `Fold`'s hash. -/
def SeedTableAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable Nat Cell)
    (mp : Nat → Option Cell) : Prop :=
  RawTableAtBy 40 seedEntryAt d a ctrl t ∧ t.Rep foldHash mp

/-- hashbrown's empty `RawTable<T>` (`RawTable::NEW`): the static empty group's address, then
`bucket_mask`, `growth_left` and `items` all `0`. -/
def emptyTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- hashbrown's static empty group (`Group::static_empty`): sixteen `EMPTY` bytes. -/
def emptyGroupLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- `.LCPI502_0`: `F64::inv`'s product's lookup (`Args.Pow`). -/
def mulLookupLabel : Label := ".LCPI502_0"

/-- `.LCPI502_1`: the scaled lanes' lookup (`gSpill`). -/
def lanesLookupLabel : Label := ".LCPI502_1"

/-- `.LCPI502_2`: the qwords `0` and `-1`, `vpsubq`'s operand for `growth_left -= x`,
`items += 1`. -/
def stepLabel : Label := ".LCPI502_2"

/-- The seeds' `reserve_rehash`'s constant pool `.LCPI276_0`: sixteen `DELETED` bytes. -/
def seedsPoolLabel : Label := ".LCPI276_0"

/-- The 16-aligned constants of 16 bytes the code and the seeds' `reserve_rehash` read: the static
empty group, the two lookups, `.LCPI502_2`, the rehash's pool. -/
def argsConsts : List (Label × List UInt8) :=
  [(emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty),
    (mulLookupLabel, [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
    (lanesLookupLabel, [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
    (stepLabel, List.replicate 8 0 ++ List.replicate 8 255),
    (seedsPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

end

end ProverX64V3Clmul.Execute.SegRun.Args
