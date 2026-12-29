module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.StateDef

/-!
# The heap of `walk::<Segment>`'s objects: its laws

`WalkKit.Heap d ra sa la r g ks bl` (`SegRun/Worker/Contract.lean`) keeps abstract what the run at
`ra`, the segment at `sa` and the Keccak steps' `Vec` at `la` hold beyond `RunAt`, `SegAt` and the
`Vec`'s header, and that they own the blocks `bl`. The loop needs those parts concrete
(`HeapParts`): the segment's tables as the generic model, its cache, pending counts, `nbump` and
links' `Vec`s (`SegFullAt`'s), the run's `RowSet` (each table at `ra + 48 + 32 t`, its count the
segment's `rows t`) and its profile `None`, the steps' lanes (`LoopKit.Lanes`).

`HeapLaws K LK`, `walk::<Mem>`'s `held_move`/`held_rows` pattern, says the abstract and the
concrete agree:

- `heap_open`: from `Heap`, the run and the segment in memory (`RunAt`, `SegAt`), the parts, the
  blocks `heapBlocks` (the streams' and counts', the segment's, the rows', the lanes');
- `heap_close`: the run and the segment in memory and the parts give `Heap`, owning `heapBlocks`,
  when the segment's empty tables point to hashbrown's static empty group (`EmptyStatic`): a kit's
  `Heap` keeps their control bytes as read-only data.

The prologue opens the heap (its `SegWalkPre.emptyCtrl` gives `EmptyStatic`), the write-back and the
error exit close it. A concrete kit whose `Heap`
is `heap_open`'s conclusion satisfies both by construction: the worker's kit proves them. Here the
laws are a hypothesis of the loop's ends.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Segment)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)

@[expose] public section

/-- **What the run at `ra`, the segment at `sa` and the steps at `la` hold beyond `RunAt`, `SegAt`
and the `Vec`'s header**: the segment's tables `h` (`h.x` its `SegAt`'s) as the generic model, its
cache, pending counts, `nbump` and the links' `Vec`s in `h.lv`; the run's `RowSet`, table `t` at
`ra + 48 + 32 t` its count the segment's `rows t`; the profile `None` (`-1` at `ra + 240`); the steps
`ks` in the lanes' blocks `lb`. -/
structure HeapParts (LK : LoopKit) (d : DataMem) (ra sa la : BitVec 64) (g : Segment)
    (ks : Array KeccakState) (x : SegTables) (h : SegHdrs) (rs : Nat → RowTable) (lb : List Region) :
    Prop where
  hx : h.x = x
  seedsGen : GenTableAt 40 encSeed ProverAsm.Model.Segments.foldHash id d (sa + 88#64) x.seedCtrl
    x.seeds SeedCell
  overGen : GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d (sa + 120#64) x.overCtrl
    x.over
  linksGen : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d (sa + 152#64)
    x.linkCtrl x.links
  cache : CacheAt d (sa + 192#64) h.cx g.cache
  pending : PendingAt d x.pending.ptr g.pending
  nbump : WordAt d (sa + 265#64) 1 g.nbump
  linkVecs : LinkVecsIn d x h.lv
  rows : ∀ t < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * t)) (rs t)
  counts : ∀ t < 6, (rs t).count = g.rows t
  prof : WordAt d (ra + 240#64) 8 (2 ^ 64 - 1)
  lanes : LK.Lanes d la ks lb

/-- The blocks the objects own: the streams' and the counts' (`RunAt`'s headers), the segment's,
the rows', the lanes'. -/
def heapBlocks (hs hc : VecHdr) (h : SegHdrs) (rs : Nat → RowTable) (lb : List Region) :
    List Region :=
  hs.block 40 ++ hc.block 4 ++ h.blocks ++ rowBlocks rs ++ lb

/-- **The segment's empty tables point to hashbrown's static empty group**: each table of bucket
mask `0` (`emptyCtrls`). -/
def EmptyStatic [Kraken.Labels] (h : SegHdrs) : Prop :=
  ∀ e ∈ emptyCtrls h, e = addrOf emptyGroupLabel

/-- **The laws of the objects' heap**: `Heap` is its parts (`HeapParts`), with the run and the
segment in memory (`RunAt`, `SegAt`), owning `heapBlocks`, the empty tables static
(`EmptyStatic`). -/
structure HeapLaws [Kraken.Labels] (K : WalkKit GPow) (LK : LoopKit) : Prop where
  heap_open : ∀ d ra sa la (r : Run) (g : Segment) ks bl, K.Heap d ra sa la r g ks bl →
    ∃ hs es hc pcs x h rs lb, RunAt d ra hs es hc pcs r ∧ SegAt d sa x g ∧
      HeapParts LK d ra sa la g ks x h rs lb ∧ bl = heapBlocks hs hc h rs lb
  heap_close : ∀ d ra sa la (r : Run) (g : Segment) ks hs es hc pcs x h rs lb,
    RunAt d ra hs es hc pcs r → SegAt d sa x g → HeapParts LK d ra sa la g ks x h rs lb →
    EmptyStatic h → K.Heap d ra sa la r g ks (heapBlocks hs hc h rs lb)

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
