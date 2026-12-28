module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Heap

/-!
# The worker's heap of a run, a segment and its Keccak steps (x86-64)

`HeapAt ro`: the run at `ra`, the segment at `sa` and the steps at `la` are in memory (`RunAt`,
`SegAt`) with their parts (`HeapParts` of the worker's `loopKit`), owning exactly `heapBlocks`, the
16 control bytes of each empty table (`emptyCtrls`) among the read-only data `ro`. It is what
`HeapLaws.heap_open` asks; `heap_close` gives it when the empty tables are hashbrown's static group.

It reads only the objects' bytes, their blocks and `ro`:

- `tabsAgree_of`: what the segment's tables read lies in its blocks or an empty table's group;
- `heapAt_move`: `WalkKit.heap_move`, the objects' bytes moved, the blocks and `ro` kept;
- `outAt_frame`: `WalkKit.out_frame`, an out's representation where memory agrees on its bytes,
  its blocks and `ro`;
- `objs_out_of`: `WalkKit.objs_out`, the objects copied into an out's bytes are an out.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Segment SegOut)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

/-- **The objects' heap**, the read-only data `ro`: the run and the segment in memory, their
parts, owning `heapBlocks`, an empty table's control bytes among `ro`. -/
def HeapAt (ro : List Region) (d : DataMem) (ra sa la : BitVec 64) (r : Run) (g : Segment)
    (ks : Array KeccakState) (bl : List Region) : Prop :=
  ∃ hs es hc pcs x h rs lb, RunAt d ra hs es hc pcs r ∧ SegAt d sa x g ∧
    HeapParts loopKit d ra sa la g ks x h rs lb ∧ bl = heapBlocks hs hc h rs lb ∧
    ∀ e ∈ emptyCtrls h, ∀ p, InRange e 16 p → InRegions ro p

variable {d d' : DataMem}

/-- An empty table's control bytes, as the generic model holds them: `EMPTY`. -/
theorem GenTableAt.ctrl_empty {K V W : Type} [DecidableEq K] {size : Nat}
    {enc : K → V → List UInt8} {hash : K → Nat} {key : K → Nat} {a ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable W} {val : V → W → Prop}
    (h : GenTableAt size enc hash key d a ctrl t val) (h0 : t.mask = 0) :
    ∀ j < 16, t.ctrl j = 0xFF := by
  obtain ⟨g, -, hm, -, hcj, -, -, mp, hrep, -⟩ := h
  intro j hj
  rw [← hcj j]
  exact (hrep.empty (hm.trans h0)).2.2 j (by omega)

/-- `HashTable.block` of a bucket size a multiple of 16. -/
theorem block_of_dvd {size : Nat} {ctrl : BitVec 64} {mask : Nat} (h16 : size % 16 = 0)
    (hm : mask ≠ 0) :
    HashTable.block size ctrl mask = [(ctrl - BitVec.ofNat 64 (size * (mask + 1)),
      size * (mask + 1) + mask + 1 + 16)] := by
  simp [HashTable.block, hm, ctrlOff_of_dvd h16]

/-- **What the segment's tables read agrees** where the segment's blocks and its empty tables'
groups do: `TabsAgree`, and the cache's control bytes and full buckets. -/
theorem tabsAgree_of {LK : LoopKit} {ra sa la : BitVec 64} {g : Segment} {ks : Array KeccakState}
    {x : SegTables} {h : SegHdrs} {rs : Nat → RowTable} {lb : List Region}
    (hP : HeapParts LK d ra sa la g ks x h rs lb)
    (hb : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2) (he : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16) :
    TabsAgree d d' x ∧ AgreeAt d d' h.cx.ctrl (HashTable.ctrlLen h.cx.t.mask) ∧
      ∀ i ≤ h.cx.t.mask, h.cx.t.Full i → AgreeAt d d' (HashTable.bucketAt h.cx.ctrl 16 i) 16 := by
  rcases h with ⟨x0, cx, lv⟩
  have hx : x0 = x := hP.hx
  subst hx
  have tSeeds := table_agree (size := 40) (ctrl := x0.seedCtrl) (mask := x0.seeds.mask)
    (ctrlB := x0.seeds.ctrl) (d := d) (d' := d')
    (fun hm ↦ hb (_, _) (by simp [SegHdrs.blocks, seedBlock, hm, Args.cellTableBlock]))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), GenTableAt.ctrl_empty hP.seedsGen hm⟩)
  have tOver := table_agree (size := 48) (ctrl := x0.overCtrl) (mask := x0.over.mask)
    (ctrlB := x0.over.ctrl) (d := d) (d' := d')
    (fun hm ↦ hb (_, _) (by simp [SegHdrs.blocks, block_of_dvd (size := 48) (by decide) hm]))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), GenTableAt.ctrl_empty hP.overGen hm⟩)
  have tLinks := table_agree (size := 32) (ctrl := x0.linkCtrl) (mask := x0.links.mask)
    (ctrlB := x0.links.ctrl) (d := d) (d' := d')
    (fun hm ↦ hb (_, _) (by simp [SegHdrs.blocks, block_of_dvd (size := 32) (by decide) hm]))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), GenTableAt.ctrl_empty hP.linksGen hm⟩)
  obtain ⟨-, mp, hrep, -⟩ := hP.cache
  have tCache := table_agree (size := 16) (ctrl := cx.ctrl) (mask := cx.t.mask)
    (ctrlB := cx.t.ctrl) (d := d) (d' := d')
    (fun hm ↦ hb (_, _) (by simp [SegHdrs.blocks, block_of_dvd (size := 16) (by decide) hm]))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), fun j hj ↦ (hrep.empty hm).2.2 j (by omega)⟩)
  refine ⟨⟨fun b hb' ↦ hb b (by simp [SegHdrs.blocks, hb']),
    fun b hb' ↦ hb b (by simp [SegHdrs.blocks, hb']), tSeeds.1, tSeeds.2, tOver.1, tOver.2,
    tLinks.1, tLinks.2, fun i hi hf v hv ↦ ?_⟩, tCache.1, tCache.2⟩
  obtain ⟨v', hv', hin⟩ := hP.linkVecs.mem i hi hf
  rw [vecHdr_unique hv' hv] at hin
  exact vec_agree (fun b hb' ↦ hb b (by simp [SegHdrs.blocks, hin b hb'])) hv.2.2.2

/-- The blocks and `ro` agree as ranges. -/
theorem agree_of_regions {bl : List Region} (hb : ∀ p, InRegions bl p → d'.get? p = d.get? p) :
    ∀ b ∈ bl, AgreeAt d d' b.1 b.2 := fun b hb' ↦
  AgreeAt.of_inRange fun p hp ↦ hb p ⟨b, hb', hp⟩

/-- **The heap where the objects' bytes moved**, their blocks and `ro` kept (`WalkKit.heap_move`). -/
theorem heapAt_move {ro : List Region} {ra sa la ra' sa' la' : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl)
    (hr : MovedAt d d' ra ra' runBytes) (hs : MovedAt d d' sa sa' segBytes)
    (hl : MovedAt d d' la la' 24) (hb : ∀ p, InRegions bl p → d'.get? p = d.get? p)
    (hro : ∀ p, InRegions ro p → d'.get? p = d.get? p) : HeapAt ro d' ra' sa' la' r g ks bl := by
  obtain ⟨hs0, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, hE⟩ := H
  have hB := agree_of_regions hb
  have hE' : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc' ↦
    AgreeAt.of_inRange fun p hp ↦ hro p (hE c hc' p hp)
  have hhb : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2 := fun b hb' ↦ hB b (by simp [heapBlocks, hb'])
  obtain ⟨ht, hcc, hcb⟩ := tabsAgree_of hP hhb hE'
  have hx := hP.hx
  subst hx
  refine ⟨hs0, es, hc, pcs, h.x, h, rs, lb,
    runAt_mv hrun hr (fun b hb' ↦ hB b (by simp [heapBlocks, hb']))
      (fun b hb' ↦ hB b (by simp [heapBlocks, hb'])), segAt_mv hseg hs ht, ?_, rfl, hE⟩
  exact {
    hx := rfl
    seedsGen := genTable_mv hP.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (hs.sub (o := 88) (by decide)) ht.seedsC ht.seedsB
    overGen := genTable_mv hP.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (hs.sub (o := 120) (by decide)) ht.overC ht.overB
    linksGen := genTable_mv hP.linksGen (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes])
      (hs.sub (o := 152) (by decide)) ht.linksC ht.linksB
    cache := cache_mv hP.cache (hs.sub (o := 192) (by decide)) hcc hcb
    pending := PendingAt.agree hP.pending
      (vec_agree (fun b hb' ↦ hhb b (by simp [SegHdrs.blocks, hb'])) hseg.pending.2.2.2)
    nbump := wordMv 265 hP.nbump hs (by decide)
    linkVecs := LinkVecsIn.agree hP.linkVecs fun i hi hf ↦ (ht.linksB i hi hf).sub (o := 8) (by decide)
    rows := fun t ht' ↦ rowTable_mv (hP.rows t ht') (hr.sub (o := 48 + 32 * t) (by unfold runBytes; omega))
      fun b hb' ↦ hB b (by
        simp only [heapBlocks, List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht', List.mem_append_left _ hb'⟩)))
    counts := hP.counts
    prof := wordMv 240 hP.prof hr (by decide)
    lanes := lanesAt_mv hP.lanes hl fun b hb' ↦ hB b (by simp [heapBlocks, hb']) }

/-- **The steps' `Vec`'s block is among the heap's blocks** (`WalkKit.heap_lanes`): `HeapParts.lanes`
(`LanesAt`: the header at `la`, its block the lanes' blocks `lb`), `lb` the last of `heapBlocks`. -/
theorem heapAt_lanes {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl) {h : VecHdr}
    {n : Nat} (hv : VecHdrAt d la h n) : ∀ b ∈ h.block 200, b ∈ bl := by
  obtain ⟨hs0, es, hc, pcs, x, hh, rs, lb, -, -, hP, rfl, -⟩ := H
  obtain ⟨hk, hkv, rfl, -, -⟩ := hP.lanes
  rw [vecHdr_unique hv hkv]
  intro b hb
  exact List.mem_append_right _ hb

/-- **The streams' `Vec`'s block is among the heap's blocks** (`WalkKit.heap_streams`):
`RunAt.streams`' header at `ra`, its block `hs.block 40` the first of `heapBlocks`. -/
theorem heapAt_streams {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl) {hs : VecHdr}
    {n : Nat} (hv : VecHdrAt d ra hs n) : ∀ b ∈ hs.block 40, b ∈ bl := by
  obtain ⟨hs0, es, hc0, pcs, x, hh, rs, lb, hrun, -, -, rfl, -⟩ := H
  rw [vecHdr_unique hv hrun.streams]
  intro b hb
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hb)))

/-- **The counts' `Vec`'s block is among the heap's blocks** (`WalkKit.heap_counts`): `RunAt.counts`'
header at `ra + 24`, its block `hc.block 4` the second of `heapBlocks`. -/
theorem heapAt_counts {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl) {hc : VecHdr}
    {n : Nat} (hv : VecHdrAt d (ra + 24#64) hc n) : ∀ b ∈ hc.block 4, b ∈ bl := by
  obtain ⟨hs0, es, hc0, pcs, x, hh, rs, lb, hrun, -, -, rfl, -⟩ := H
  rw [vecHdr_unique hv hrun.counts]
  intro b hb
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hb)))

/-- The six tables' headers as `WalkMem.RowSetAt` takes them. -/
def rowHdrs (rs : Nat → RowTable) : List WalkMem.RowsHdr :=
  (List.range 6).map fun t ↦ ⟨(rs t).outer, (rs t).chunks.map Prod.fst⟩

/-- **Six tables of rows, table `t` at `48 + 32 t`, are a `RowSet` at `48`.** -/
theorem rowSetAt_rowHdrs {ra : BitVec 64} {rs : Nat → RowTable}
    (h : ∀ t < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * t)) (rs t)) :
    WalkMem.RowSetAt d (ra + 48#64) (rowHdrs rs) := by
  refine ⟨by simp [rowHdrs], fun j hj ↦ ?_⟩
  have hj6 : j < 6 := by simpa [rowHdrs] using hj
  have hT := h j hj6
  refine ⟨(rs j).count, ?_⟩
  have e : (rowHdrs rs)[j]'hj = ⟨(rs j).outer, (rs j).chunks.map Prod.fst⟩ := by simp [rowHdrs]
  have ea : ra + 48#64 + BitVec.ofNat 64 (32 * j) = ra + BitVec.ofNat 64 (48 + 32 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, ea]
  refine ⟨?_, hT.count, ?_, fun i hi ↦ ?_⟩
  · show VecHdrAt d _ (rs j).outer ((rs j).chunks.map Prod.fst).length
    rw [List.length_map]
    exact hT.outer
  · show ((rs j).chunks.map Prod.fst).length = _
    rw [List.length_map]
    exact hT.nChunks
  · have hi' : i < (rs j).chunks.length := by simpa using hi
    show ((rs j).chunks.map Prod.fst)[i].cap.toNat = _ ∧
      VecHdrAt d _ ((rs j).chunks.map Prod.fst)[i] _
    rw [List.getElem_map]
    have hc := hT.chunks i hi'
    rw [hT.lens i hi'] at hc
    exact ⟨hT.caps i hi', hc⟩

/-- **The run's `RowSet` at `ra + 48`** (`WalkKit.heap_rows`): `HeapParts.rows`' tables (`RowTableAt`,
table `t` at `48 + 32 t`) as `WalkMem.RowSetAt`, their blocks (`rowBlocks`) among `heapBlocks`. -/
theorem heapAt_rows {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl) :
    ∃ rh, WalkMem.RowSetAt d (ra + 48#64) rh ∧ ∀ b ∈ WalkMem.rowSetBlocks rh, b ∈ bl := by
  obtain ⟨hs0, es, hc0, pcs, x, hh, rs, lb, -, -, hP, rfl, -⟩ := H
  refine ⟨rowHdrs rs, rowSetAt_rowHdrs hP.rows, fun b hb ↦ ?_⟩
  unfold rowHdrs at hb
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi6 : i < 6 := by
    have := List.lt_length_left_of_zip hi
    simpa using this
  rw [List.getElem_zip] at hb
  simp only [List.getElem_map, List.getElem_range, WalkMem.RowsHdr.blocks] at hb
  have hrb : WalkMem.rowBytes[i]'(List.lt_length_right_of_zip hi) = SegWalk.rowBytes i := by
    rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | exact absurd hi6 (by omega)
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi6, ?_⟩
  rcases List.mem_append.1 hb with h1 | h1
  · exact List.mem_append_left _ h1
  · obtain ⟨v, hv, hbv⟩ := List.mem_flatMap.1 h1
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hv
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨ch, hch, ?_⟩)
    rw [← hrb]
    exact hbv

/-- **An out where memory agrees** on its bytes, the blocks its objects own and `ro`
(`WalkKit.out_frame`): its run's and segment's blocks are the heap's. -/
theorem outAt_frame {ro : List Region} {o : BitVec 64} {x : OutHdrs} {g : SegOut} {bl : List Region}
    (H : HeapAt ro d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl) (hO : OutAt d o x g)
    (hag : ∀ p, InRange o outBytes p ∨ InRegions bl p → d'.get? p = d.get? p)
    (hro : ∀ p, InRegions ro p → d'.get? p = d.get? p) : OutAt d' o x g := by
  obtain ⟨hs0, es, hc, pcs, x0, h, rs, lb, hrun, hseg, hP, rfl, hE⟩ := H
  have hB := agree_of_regions fun p hp ↦ hag p (.inr hp)
  have hout : AgreeAt d d' o outBytes := AgreeAt.of_inRange fun p hp ↦ hag p (.inl hp)
  have hE' : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc' ↦
    AgreeAt.of_inRange fun p hp ↦ hro p (hE c hc' p hp)
  have hhb : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2 := fun b hb' ↦ hB b (by simp [heapBlocks, hb'])
  have ht := (tabsAgree_of hP hhb hE').1
  have e1 := vecHdr_unique hO.run.streams hrun.streams
  have e2 := vecHdr_unique hO.run.counts hrun.counts
  refine ⟨runAt_mv hO.run ((AgreeAt.moved hout).sub0 (by decide)) (fun b hb' ↦ hB b ?_)
      (fun b hb' ↦ hB b ?_),
    segAt_mv hO.seg ((AgreeAt.moved hout).sub (o := 288) (by decide))
      (TabsAgree.of_same hO.seg hseg ht),
    VecHdrAt.agree hO.lanes (hout.sub (o := 560) (by decide))⟩
  · rw [e1] at hb'; simp [heapBlocks, hb']
  · rw [e2] at hb'; simp [heapBlocks, hb']

/-- **The objects copied into an out's bytes are an out** (`WalkKit.objs_out`): the heap's run,
segment and steps' header at `o`, `o + 288`, `o + 560`. -/
theorem objs_out_of {ro : List Region} {ra sa la o : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl)
    (hr : MovedAt d d' ra o runBytes) (hs : MovedAt d d' sa (o + 288#64) segBytes)
    (hl : MovedAt d d' la (o + 560#64) 24) (hb : ∀ p, InRegions bl p → d'.get? p = d.get? p)
    (hro : ∀ p, InRegions ro p → d'.get? p = d.get? p) : ∃ x', OutAt d' o x' (r, g, ks) := by
  obtain ⟨hs0, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, hE⟩ := H
  have hB := agree_of_regions hb
  have hE' : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc' ↦
    AgreeAt.of_inRange fun p hp ↦ hro p (hE c hc' p hp)
  have hhb : ∀ b ∈ h.blocks, AgreeAt d d' b.1 b.2 := fun b hb' ↦ hB b (by simp [heapBlocks, hb'])
  have ht := (tabsAgree_of hP hhb hE').1
  obtain ⟨hv, hh, -, -⟩ : LanesAt d la ks lb := hP.lanes
  exact ⟨⟨hs0, es, hc, pcs, x, hv⟩,
    runAt_mv hrun hr (fun b hb' ↦ hB b (by simp [heapBlocks, hb']))
      (fun b hb' ↦ hB b (by simp [heapBlocks, hb'])),
    segAt_mv hseg hs ht, vecHdr_mv hh hl⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
