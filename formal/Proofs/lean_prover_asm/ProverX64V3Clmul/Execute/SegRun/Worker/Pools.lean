module

public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Hints.Contract

/-!
# The read-only data `walk::<Segment>`'s callees read (x86-64)

The constant pools the segment's functions read (`Segment::over`'s and `link`'s lookups,
`Cell::UNWRITTEN`, the cache insert's pools), and `walkRo`: those and `TABLE`'s closure's vtable
word, which a call on the segment never writes, but which must lie off `bounded_dlog`'s `TABLE` and
the table built in it, which such a call may write. `SegWalkPre` (`Worker/Contract.lean`) asks this
of `walk::<Segment>`'s caller; `SegOn` (`SegWalk/Held.lean`) carries it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints

@[expose] public section

/-- `Segment::over`'s growth/items lookup (`.zero 8; .quad -1`). -/
def overPoolLabel : Label := ".LCPI522_0"
/-- `Segment::link`'s, the same 16 bytes. -/
def linkPoolLabel : Label := ".LCPI531_0"
/-- `Cell::UNWRITTEN` (32 zero bytes), which `over` copies for a cell past the pages. -/
def unwrittenLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"

/-- The lookups' 16 bytes: 8 zero bytes, then `-1`. -/
def poolBytes : List UInt8 := List.replicate 8 0 ++ List.replicate 8 0xFF

/-- The rodata constants `over` and `link` read: the two lookups and `Cell::UNWRITTEN`. -/
def poolRegions [Kraken.Labels] : List Region :=
  [(addrOf overPoolLabel, 16), (addrOf linkPoolLabel, 16), (addrOf unwrittenLabel, 32)]

/-- The cache insert's constant pool, `.LCPI530_0` (`.zero 8; .quad -1`), its `vmovdqa` of
`growth_left` and `items`. -/
def cachePoolLabel : Label := ".LCPI530_0"

/-- The cache's `reserve_rehash` constant pool, `.LCPI278_0`: sixteen `DELETED` bytes, which its
in-place rehash ors into the control bytes. -/
def cacheRehashPoolLabel : Label := ".LCPI278_0"

/-- The constant pools the cache insert and its `reserve_rehash` read. -/
def cachePools : List (Label × List UInt8) :=
  [(cachePoolLabel, List.replicate 8 0 ++ List.replicate 8 0xFF),
    (cacheRehashPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

/-- The overlay's `reserve_rehash` constant pool, `.LCPI277_0`: sixteen `DELETED` bytes, which its
in-place rehash ors into the control bytes. `Segment::over` calls it. -/
def overRehashPoolLabel : Label := ".LCPI277_0"

/-- The constant pools the overlay's `reserve_rehash` reads. -/
def overRehashPools : List (Label × List UInt8) :=
  [(overRehashPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

/-- **The constants `walk::<Segment>`'s own code reads** beside `cpu::hints`' lookups
(`lookupLabels`), and those of the tables' `reserve_rehash` copies its callees call:
`.LCPI520_1`, the `G_SPILL` nibble table of the inlined field products
(`vmovdqa .LCPI520_1(%rip)`, `MUL`'s product in the handler; its 16 bytes `gSpillLo`, `gSpillHi`
of `Field/Powers/Exec.lean`, as the assembly's `.byte` directives at `.LCPI520_1` give them); the
links' `reserve_rehash`'s (`HashTable.linksPools`, `Segment::link`) and the overlay's (`overRehashPools`, `Segment::over`). -/
def segConsts : List (Label × List UInt8) :=
  [(".LCPI520_1", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
    (HashTable.linksPoolLabel, List.replicate 16 HashTable.ctrlDeleted),
    (overRehashPoolLabel, List.replicate 16 HashTable.ctrlDeleted)]

/-- The pools' regions: over's and link's, the cache insert's, `walk::<Segment>`'s own. -/
def segPoolRegions [Kraken.Labels] : List Region :=
  poolRegions ++ HashTable.poolRegions cachePools ++ HashTable.poolRegions segConsts

/-- **The read-only data a call on the segment reads and `ConstsOffTable` leaves out**: `TABLE`'s
closure's vtable word, the pools (`segPoolRegions`). -/
def walkRo [Kraken.Labels] : List Region := (addrOf vtableLabel + 32#64, 8) :: segPoolRegions

end

end ProverX64V3Clmul.Execute.SegWalk
