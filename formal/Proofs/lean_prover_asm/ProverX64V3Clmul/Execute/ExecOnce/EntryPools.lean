module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryImage
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt

/-!
# The constant pools, from the loaded image

A list of constant pools whose entries are tables of `proverRodata`, each 16-aligned in `tableAlign`, is in the
memory of a loaded image (`poolsAt_of_image`); so are the segment workers' (`segPoolsAt_of_image`). The checks read
the lists as they are: a further pool needs no change here if `segPool_mem` still holds.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64

public section

variable [Kraken.Labels] {d : DataMem}

/-- **Constant pools of the image**: their bytes, and their alignment by `tableAlign`. -/
theorem poolsAt_of_image (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    {ps : List (Label × List UInt8)} (hm : ∀ t ∈ ps, t ∈ proverRodata)
    (ha : ∀ t ∈ ps, ProverAsm.Statement.tableAlign t.1 = 16) : HashTable.PoolsAt d ps := by
  intro t ht
  have ht' := h t (hm t ht)
  have hal := ht'.2
  rw [ha t ht] at hal
  exact ⟨ht'.1, hal⟩

/-- The segment workers' lookups, as one list. -/
def segLookups : List (Label × List UInt8) :=
  [(SegWalk.overPoolLabel, SegWalk.poolBytes), (SegWalk.linkPoolLabel, SegWalk.poolBytes)]

omit [Kraken.Labels] in
private theorem segPools_align : ∀ t ∈ segLookups ++ (SegWalk.cachePools ++ SegWalk.segConsts),
    ProverAsm.Statement.tableAlign t.1 = 16 := by
  decide +kernel

/-- The cache insert's two pools are apart: no byte of the first is `DELETED`. -/
private theorem cachePools_apart (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    (h1 : NoWrap (addrOf SegWalk.cachePoolLabel) 16) (h2 : NoWrap (addrOf SegWalk.cacheRehashPoolLabel) 16) :
    Apart (addrOf SegWalk.cachePoolLabel) 16 (addrOf SegWalk.cacheRehashPoolLabel) 16 := by
  have b1 : BytesAt d (addrOf SegWalk.cachePoolLabel) (List.replicate 8 0 ++ List.replicate 8 0xFF) :=
    (h _ (segPool_mem (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))).1).1
  have b2 : BytesAt d (addrOf SegWalk.cacheRehashPoolLabel) (List.replicate 16 HashTable.ctrlDeleted) :=
    (h _ (segPool_mem (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self)))).1).1
  have hne : HashTable.ctrlDeleted ∉ (List.replicate 8 0 ++ List.replicate 8 0xFF : List UInt8) := by decide
  refine apart_of_disjoint h1 h2 (by decide) (by decide) fun i hi hin ↦ ?_
  obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.InRange.offset hin
  have hi' : i < (List.replicate 8 0 ++ List.replicate 8 0xFF : List UInt8).length := hi
  have e1 := b1 i hi'
  have e2 := b2 j (by rw [List.length_replicate]; exact hj)
  rw [e, e1, Option.some.injEq, List.getElem_replicate] at e2
  exact hne (e2 ▸ List.getElem_mem hi')

omit [Kraken.Labels] in
private theorem memLinkPools_ok : ∀ t ∈ WalkMem.memLinkPools,
    t ∈ proverConstants ∧ ProverAsm.Statement.tableAlign t.1 = 16 := by
  decide +kernel

omit [Kraken.Labels] in
theorem memLinkPool_mem {t : Label × List UInt8} (ht : t ∈ WalkMem.memLinkPools) : t ∈ proverRodata :=
  mem_constants (memLinkPools_ok t ht).1

/-- **`Mem::link`'s constant pools**, from the image. -/
theorem memLinkPools_of_image (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) :
    HashTable.PoolsAt d WalkMem.memLinkPools :=
  poolsAt_of_image h (fun _ ht ↦ memLinkPool_mem ht) fun t ht ↦ (memLinkPools_ok t ht).2

/-- **The segment workers' constant pools**, from the image; the cache insert's two not wrapping. -/
theorem segPoolsAt_of_image (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    (h1 : NoWrap (addrOf SegWalk.cachePoolLabel) 16) (h2 : NoWrap (addrOf SegWalk.cacheRehashPoolLabel) 16) :
    SegWalk.SegPoolsAt d := by
  have hP : HashTable.PoolsAt d (segLookups ++ (SegWalk.cachePools ++ SegWalk.segConsts)) :=
    poolsAt_of_image h (fun _ ht ↦ (segPool_mem ht).1) segPools_align
  have hD : ProverAsm.Statement.TranscriptTier.Disjoint
      [(addrOf SegWalk.cachePoolLabel, 16), (addrOf SegWalk.cacheRehashPoolLabel, 16)] := by
    refine ⟨fun r hr ↦ ?_, List.pairwise_pair.2 (cachePools_apart h h1 h2)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  exact
    { lookups := fun l hl ↦ hP (l, SegWalk.poolBytes)
        (List.mem_append_left _ (List.mem_map_of_mem (f := fun l ↦ (l, SegWalk.poolBytes)) hl))
      unwritten := (h _ unwritten_mem).1
      cache := fun t ht ↦ hP t (List.mem_append_right _ (List.mem_append_left _ ht))
      cacheDisj := hD
      seg := fun t ht ↦ hP t (List.mem_append_right _ (List.mem_append_right _ ht)) }

end

end ProverX64V3Clmul.Execute.ExecOnce
