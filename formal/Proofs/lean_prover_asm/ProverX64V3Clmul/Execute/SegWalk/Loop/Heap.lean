module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.State

/-!
# The blocks of `walk::<Segment>`'s objects (x86-64)

`HeapParts`: the headers of what the run, the segment, its rows and its Keccak steps own; `heapBlocks`: their blocks.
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

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
