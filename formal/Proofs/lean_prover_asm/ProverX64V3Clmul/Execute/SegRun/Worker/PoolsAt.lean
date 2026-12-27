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

public section

variable [Kraken.Labels] {d d' : DataMem}

/-- Constant pools stay where memory agrees on their regions. -/
theorem poolsAt_of_agree {ps : List (Label × List UInt8)} (h : HashTable.PoolsAt d ps)
    (hag : ∀ q, InRegions (HashTable.poolRegions ps) q → d'.get? q = d.get? q) :
    HashTable.PoolsAt d' ps := fun p hp ↦
  ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h p hp).1 fun _ hi ↦
    hag _ ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, inRange_off0 hi⟩, (h p hp).2⟩

/-- **The pools stay** where memory agrees on their regions. -/
theorem SegPoolsAt.of_agree (h : SegPoolsAt d)
    (hag : ∀ q, InRegions segPoolRegions q → d'.get? q = d.get? q) : SegPoolsAt d' := by
  unfold segPoolRegions at hag
  have own : ∀ {q : BitVec 64}, InRegions poolRegions q → d'.get? q = d.get? q :=
    fun ⟨r, hr, hq⟩ ↦ hag _ ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩
  refine ⟨fun l hl ↦ ⟨ProverX64V3Clmul.Hints.BytesAt.of_agree (h.lookups l hl).1 fun i hi ↦
      own ⟨(addrOf l, 16), ?_, inRange_off0 hi⟩, (h.lookups l hl).2⟩,
    ProverX64V3Clmul.Hints.BytesAt.of_agree h.unwritten fun i hi ↦ own
      ⟨(addrOf unwrittenLabel, 32),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), inRange_off0 ?_⟩,
    poolsAt_of_agree h.cache fun q ⟨r, hr, hq⟩ ↦
      hag q ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hq⟩, h.cacheDisj,
    poolsAt_of_agree h.seg fun q ⟨r, hr, hq⟩ ↦ hag q ⟨r, List.mem_append_right _ hr, hq⟩⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp hl
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · rwa [List.length_replicate] at hi

/-- No pool is empty. -/
theorem segPoolRegions_pos : ∀ r ∈ segPoolRegions, 0 < r.2 := by
  have h1 : ∀ q ∈ cachePools, 0 < q.2.length := by decide
  have h2 : ∀ q ∈ segConsts, 0 < q.2.length := by decide
  intro r hr
  unfold segPoolRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Nat.succ_pos _
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact h1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact h2 q hq

end

end ProverX64V3Clmul.Execute.SegWalk
