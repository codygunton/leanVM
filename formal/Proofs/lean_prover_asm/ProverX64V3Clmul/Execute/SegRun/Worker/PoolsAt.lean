module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Pools
public import ProverX64V3Clmul.Hints.Words

/-!
# The segment workers' constant pools in memory (x86-64)

`SegPoolsAt d`: memory `d` holds the constant pools of `walk::<Segment>` and its callees
(`segPoolRegions`): `Segment::over`'s and `link`'s lookups, `Cell::UNWRITTEN`, the cache insert's
pools and `walk::<Segment>`'s own (`segConsts`). A segment worker's precondition takes them
(`WorkerPre.pools`, `WorkerPre.segConsts`); the linked image holds them
(`ExecOnce.SegRunImage.segPools`). The proofs here do not depend on the entries of the lists.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **The segment workers' constant pools** in `d`: their bytes and alignments, the cache insert's
apart from each other. -/
structure SegPoolsAt [Kraken.Labels] (d : DataMem) : Prop where
  lookups : ∀ l ∈ [overPoolLabel, linkPoolLabel],
    BytesAt d (addrOf l) poolBytes ∧ (addrOf l).toNat % 16 = 0
  unwritten : BytesAt d (addrOf unwrittenLabel) (List.replicate 32 0)
  cache : HashTable.PoolsAt d cachePools
  cacheDisj : ProverAsm.Statement.TranscriptTier.Disjoint (HashTable.poolRegions cachePools)
  seg : HashTable.PoolsAt d segConsts

end

end ProverX64V3Clmul.Execute.SegWalk
