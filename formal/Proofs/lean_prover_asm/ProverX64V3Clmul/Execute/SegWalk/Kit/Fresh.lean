module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap

/-!
# The fresh objects' heap (x86-64)

`heapAt_init`: the fresh run, segment and empty `Vec<Lanes>` the worker builds (`FreshAt`, the
seeds' table `Prediction::args` returned) are `HeapAt`, owning the streams', the counts' and the
seeds' blocks (`WalkKit.heap_init`):

- `emptyHT`, `rawTable_empty`, `genTable_empty`: hashbrown's empty table (`RawTable::NEW`) at the
  static empty group, as the generic model;
- `withVal`, `Rep.withVal`: a table's buckets valued anew, holding the map of its full buckets;
- `seedVal`, `genTable_of_seedTable`: the seeds' table as the generic model, each bucket's 36 bytes
  past its key read off memory (`SeedCell`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run Cell)
open ProverAsm.Model.Segments (Segment)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

variable {d : DataMem}

/-! ## hashbrown's empty table -/

/-- hashbrown's empty table (`RawTable::NEW`): one bucket, no entry, its control bytes `EMPTY`;
keys `kf` and values `v` where nothing reads them. -/
def emptyHT {K V : Type} (kf : Nat → K) (v : V) : RawTable K V :=
  ⟨0, 0, 0, fun _ ↦ ctrlEmpty, kf, fun _ ↦ v⟩

/-- **hashbrown's empty table holds the empty map.** -/
theorem emptyHT_rep {K V : Type} [DecidableEq K] (hash : K → Nat) (kf : Nat → K) (v : V) :
    (emptyHT kf v).Rep hash (fun _ ↦ none) where
  pow2 := ⟨0, rfl⟩
  small := .inl rfl
  empty := fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  ctrlOk := fun _ _ ↦ .inl rfl
  mirror := fun j _ ↦ by simp [RawTable.trail, emptyHT]
  full := fun _ _ h ↦ by simp [emptyHT, RawTable.Full, ctrlEmpty] at h
  h2Ok := fun _ _ h ↦ by simp [emptyHT, RawTable.Full, ctrlEmpty] at h
  uniq := fun _ _ _ _ h ↦ by simp [emptyHT, RawTable.Full, ctrlEmpty] at h
  reach := fun _ _ h ↦ by cases h
  items := rfl
  growth := rfl

/-- **hashbrown's empty table at `a`**: its header's words (the static group `e`, all else `0`),
`e` 16-aligned holding 16 `EMPTY` bytes. -/
theorem rawTable_empty {K V : Type} {size : Nat} {enc : K → V → List UInt8} {a e : BitVec 64}
    (kf : Nat → K) (v : V) (hp : WordAt d a 8 e.toNat) (hm : WordAt d (a + 8#64) 8 0)
    (hg : WordAt d (a + 16#64) 8 0) (hi : WordAt d (a + 24#64) 8 0) (hal : e.toNat % 16 = 0)
    (hby : BytesAt d e (List.replicate 16 ctrlEmpty)) :
    HashTable.RawTableAt size enc d a e (emptyHT kf v) where
  ptr := hp
  mask := hm
  growth := hg
  items := hi
  align := hal
  ctrlBytes j hj := by
    have hj' : j < 16 := by simpa [HashTable.ctrlLen, emptyHT] using hj
    rw [hby j (by simpa using hj'), List.getElem_replicate]
    rfl
  elems _ _ hf := absurd (show ctrlEmpty.toNat < 0x80 from hf) (by decide)

/-- **hashbrown's empty table at `a` as the generic model** of a segments' table of one bucket,
no item, its control bytes `EMPTY`, its keys `kf`'s. -/
theorem genTable_empty {K V W : Type} [DecidableEq K] {size : Nat} {enc : K → V → List UInt8}
    {hash : K → Nat} {key : K → Nat} {a e : BitVec 64} {t : ProverAsm.Model.Segments.RawTable W}
    {val : V → W → Prop} (hp : WordAt d a 8 e.toNat) (hm : WordAt d (a + 8#64) 8 0)
    (hg : WordAt d (a + 16#64) 8 0) (hi : WordAt d (a + 24#64) 8 0) (hal : e.toNat % 16 = 0)
    (hby : BytesAt d e (List.replicate 16 ctrlEmpty)) (htm : t.mask = 0) (hti : t.items = 0)
    (htc : ∀ j, t.ctrl j = ctrlEmpty) (kf : Nat → K) (hk : ∀ i, key (kf i) = t.key i) (v : V) :
    GenTableAt size enc hash key d a e t val := by
  have nf : ∀ i, ¬ (t.ctrl i).toNat < 0x80 := fun i ↦ by rw [htc i]; decide
  refine ⟨emptyHT kf v, rawTable_empty kf v hp hm hg hi hal hby, htm.symm, hti.symm,
    fun j ↦ (htc j).symm, hk, fun i _ hf ↦ absurd hf (nf i), fun _ ↦ none, emptyHT_rep hash kf v,
    fun k ↦ ⟨fun h ↦ absurd h (by simp), fun ⟨i, _, hf, _⟩ ↦ absurd hf (nf i)⟩⟩

/-! ## A table valued anew -/

/-- The table `t` with bucket `i` valued `f i`. -/
def withVal {K V V' : Type} (t : RawTable K V) (f : Nat → V') : RawTable K V' :=
  ⟨t.mask, t.items, t.growth, t.ctrl, t.key, f⟩

theorem probeAt_withVal {K V V' : Type} (t : RawTable K V) (f : Nat → V') (h : Nat) :
    ∀ n, (withVal t f).probeAt h n = t.probeAt h n
  | 0 => rfl
  | n + 1 => by
    show ((withVal t f).probeAt h n + 16 * n + 16) &&& t.mask = _
    rw [probeAt_withVal t f h n]; rfl

open Classical in
/-- The map of `t`'s full buckets, bucket `i`'s key to `f i`. -/
noncomputable def fullMap {K V V' : Type} (t : RawTable K V) (f : Nat → V') (k : K) : Option V' :=
  if h : ∃ i ≤ t.mask, t.Full i ∧ t.key i = k then some (f h.choose) else none

/-- **A table valued anew holds its full buckets' map.** -/
theorem Rep.withVal {K V V' : Type} [DecidableEq K] {hash : K → Nat} {t : RawTable K V}
    {m : K → Option V} (hr : t.Rep hash m) (f : Nat → V') :
    (withVal t f).Rep hash (fullMap t f) where
  pow2 := hr.pow2
  small := hr.small
  empty := hr.empty
  ctrlOk := hr.ctrlOk
  mirror := hr.mirror
  full i hi hf := by
    have hex : ∃ i' ≤ t.mask, t.Full i' ∧ t.key i' = t.key i := ⟨i, hi, hf, rfl⟩
    obtain ⟨hj, hfj, hkj⟩ := hex.choose_spec
    show fullMap t f (t.key i) = some (f i)
    simp only [fullMap, hex, ↓reduceDIte]
    exact congrArg (fun j ↦ some (f j)) (hr.uniq _ hj _ hi hfj hf hkj)
  h2Ok := hr.h2Ok
  uniq := hr.uniq
  reach k v hk := by
    unfold fullMap at hk
    split at hk
    · rename_i hex
      obtain ⟨i, hi, hf, rfl⟩ := hex
      obtain ⟨n, hn, j, hj, h1, h2, h3⟩ := hr.reach _ _ (hr.full i hi hf)
      refine ⟨n, hn, j, hj, ?_, ?_, ?_⟩ <;> simp only [probeAt_withVal]
      · exact h1
      · exact h2
      · exact h3
    · cases hk
  items := hr.items
  growth := hr.growth

/-! ## The seeds' table -/

/-- A seeds' bucket's 36 bytes past its key, read off memory (`0` where unmapped). -/
def seedVal (d : DataMem) (b : BitVec 64) : Vector UInt8 36 :=
  Vector.ofFn fun j ↦ (d.get? (b + BitVec.ofNat 64 (4 + j.val))).getD 0

theorem seedVal_get (d : DataMem) (b : BitVec 64) {j : Nat} (hj : j < 36) :
    (seedVal d b).toList[j]'(by simpa using hj) = (d.get? (b + BitVec.ofNat 64 (4 + j))).getD 0 := by
  simp [seedVal]

/-- Bytes `lo` to `lo + n` of a seed's 36 read as a number: the word at its `4 + lo`. -/
theorem leNat_seedVal (d : DataMem) (b : BitVec 64) {lo n : Nat} (hle : lo + n ≤ 36) :
    leNat ((seedVal d b).toList.extract lo (lo + n)) = wordOf d (b + BitVec.ofNat 64 (4 + lo)) n := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  have hlen : (((seedVal d b).toList.drop lo).take n).length = n := by simp; omega
  unfold leNat wordOf
  rw [hlen]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  have hi := List.mem_range.1 hi
  have e : (((seedVal d b).toList.drop lo).take n).getD i 0 =
      (d.get? (b + BitVec.ofNat 64 (4 + lo) + BitVec.ofNat 64 i)).getD 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi),
      Option.getD_some, List.getElem_take, List.getElem_drop, seedVal_get d b (by omega),
      add_ofNat_add, Nat.add_assoc]
  rw [e]

/-- A seed's bucket's byte past its key's 4: the 36 bytes'. -/
theorem encSeed_get_hi (k : Nat) (v : Vector UInt8 36) {idx : Nat} (h : idx < (encSeed k v).length)
    (h4 : ¬ idx < 4) : (encSeed k v)[idx] = v.toList[idx - 4]'(by
      simp [encSeed, HashTable.u32Bytes] at h; simp; omega) := by
  simp [encSeed, List.getElem_append, HashTable.u32Bytes, h4]

/-- **A seed's 36 bytes decode to its cell** (`SeedCell`), the cell at the bucket's `8`. -/
theorem seedCell_of {b : BitVec 64} {c : Cell} (h : CellAt d (b + 8#64) c) :
    SeedCell (seedVal d b) c := by
  have w : ∀ (o lo n v : Nat), 4 + lo = 8 + o → lo + n ≤ 36 →
      WordAt d (b + 8#64 + BitVec.ofNat 64 o) n v →
      leNat ((seedVal d b).toList.extract lo (lo + n)) = v := by
    intro o lo n v e hle hw
    rw [leNat_seedVal d b hle, e, ← add_ofNat_add]
    exact hw.2
  have c0 : WordAt d (b + 8#64 + BitVec.ofNat 64 0) 8 c.word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.c0
  exact ⟨w 0 4 8 _ rfl (by decide) c0, w 8 12 8 _ rfl (by decide) h.c1,
    w 16 20 8 _ rfl (by decide) h.c2, w 24 28 4 _ rfl (by decide) h.count,
    w 28 32 1 _ rfl (by decide) h.state⟩

/-- **The seeds' table as the generic model** (`GenTableAt`), each full bucket's 36 bytes past its
key the cell's (`SeedCell`): the buckets' block data memory, for their padding. -/
theorem genTable_of_seedTable {a ctrl : BitVec 64} {ts : RawTable Nat Cell} {mp : Nat → Option Cell}
    (h : Args.SeedTableAt d a ctrl ts mp)
    (hmap : ts.mask ≠ 0 → Mapped d (Args.cellTableBlock ctrl ts.mask).1
      (Args.cellTableBlock ctrl ts.mask).2) :
    GenTableAt 40 encSeed ProverAsm.Model.Segments.foldHash id d a ctrl ts.toSeg SeedCell := by
  obtain ⟨hA, hr⟩ := h
  let f := fun i ↦ seedVal d (HashTable.bucketAt ctrl 40 i)
  refine ⟨withVal ts f, ⟨hA.ptr, hA.mask, hA.growth, hA.items, hA.align, hA.ctrlBytes,
    fun i hi hf ↦ ?_⟩, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun i hi hf ↦ seedCell_of (hA.elems i hi hf).2, fullMap ts f, Rep.withVal hr f, fun k ↦ ?_⟩
  · -- a full bucket's 40 bytes: the key's `u32`, then the 36 bytes read
    obtain ⟨hk, -⟩ := hA.elems i hi hf
    have hi' : i ≤ ts.mask := hi
    have hm0 : ts.mask ≠ 0 := fun h0 ↦ by
      have := (hr.empty h0).2.2 i (by omega)
      change (ts.ctrl i).toNat < 0x80 at hf
      rw [this] at hf
      exact absurd hf (by decide)
    have hkl : ts.key i < 2 ^ 32 := hk.lt_pow
    -- each byte of the bucket is mapped: the bucket lies in the table's block
    have hmb : ∀ j < 40, (d.get? (HashTable.bucketAt ctrl 40 i + BitVec.ofNat 64 j)).isSome := by
      intro j hj
      have hle : 40 * (i + 1) ≤ 40 * (ts.mask + 1) := Nat.mul_le_mul_left _ (by omega)
      have e : HashTable.bucketAt ctrl 40 i + BitVec.ofNat 64 j =
          (Args.cellTableBlock ctrl ts.mask).1 +
            BitVec.ofNat 64 (40 * (ts.mask + 1) - 40 * (i + 1) + j) := by
        unfold HashTable.bucketAt Args.cellTableBlock
        rw [sub_eq_base_add ctrl hle, add_ofNat_add]
      rw [e]
      exact hmap hm0 _ (by unfold Args.cellTableBlock; simp only; omega)
    intro idx hidx
    have hlen : (encSeed (ts.key i) (f i)).length = 40 := by
      simp [encSeed, HashTable.u32Bytes]
    have hidx' : idx < 40 := hlen ▸ hidx
    by_cases h4 : idx < 4
    · rw [ProverX64V3Clmul.Hints.get?_of_wordAt hk h4]
      have e : (withVal ts f).key i = ts.key i := rfl
      simp [encSeed, HashTable.u32Bytes, h4, e,
        Nat.mod_eq_of_lt (show ts.key i < 4294967296 from hkl)]
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hmb idx hidx')
      have hv : (f i).toList[idx - 4]'(by simp; omega) = y := by
        rw [seedVal_get d _ (by omega), Nat.add_sub_cancel' (by omega), hy]; rfl
      rw [hy, encSeed_get_hi _ _ hidx h4]
      exact congrArg some hv.symm
  · unfold fullMap
    split
    · rename_i hex; exact ⟨fun _ ↦ hex, fun _ ↦ rfl⟩
    · rename_i hex; exact ⟨fun h ↦ absurd h (by simp), fun h' ↦ absurd h' hex⟩

/-! ## The fresh objects -/

/-- **The fresh objects' heap** (`WalkKit.heap_init`): the run, the fresh segment (empty `Vec`s, no
row, the seeds' table `Prediction::args` returned, the overlay, the links and the cache hashbrown's
empty table at the static group `e`), the empty steps' `Vec`; owning the streams', the counts' and
the seeds' blocks; an empty table's group `e`, among `ro`. -/
theorem heapAt_init {ro : List Region} {ra sa la e : BitVec 64} {r : Run} {g : Segment}
    {hs : VecHdr} {es : Nat → BitVec 64 × Nat} {hc : VecHdr} {pcs : Nat} {x : SegTables}
    (hrun : RunAt d ra hs es hc pcs r) (hseg : SegAt d sa x g) (hF : FreshAt d ra sa la e)
    (hro : ∀ p, InRange e 16 p → InRegions ro p) (hby : BytesAt d e (List.replicate 16 ctrlEmpty))
    (hal : e.toNat % 16 = 0) (hsc : x.seeds.mask = 0 → x.seedCtrl = e)
    (hst : ∃ ts mp, Args.SeedTableAt d (sa + 88#64) x.seedCtrl ts mp ∧ ts.toSeg = x.seeds)
    (hsm : ∀ b ∈ seedBlock x, Mapped d b.1 b.2) (hoc : ∀ j, x.over.ctrl j = ctrlEmpty)
    (hlc : ∀ j, x.links.ctrl j = ctrlEmpty) (hlk : ∀ i, x.links.key i < 2 ^ 32)
    (hcache : g.cache = fun _ ↦ none) (hpend : g.pending = #[]) (hnb : g.nbump = 0)
    (hrows : g.rows = fun _ ↦ 0) :
    HeapAt ro d ra sa la r g #[] (hs.block 40 ++ hc.block 4 ++ seedBlock x) := by
  -- a word at `sa + x + y`, from one at `sa + (x + y)`
  have mv : ∀ {o k v : Nat}, WordAt d (sa + BitVec.ofNat 64 (o + k)) 8 v →
      WordAt d (sa + BitVec.ofNat 64 o + BitVec.ofNat 64 k) 8 v := fun h ↦ by rwa [add_ofNat_add]
  have eqW : ∀ {a : BitVec 64} {u v : Nat}, WordAt d a 8 u → WordAt d a 8 v → u = v :=
    fun h1 h2 ↦ h1.2.symm.trans h2.2
  obtain ⟨fv1, fv2, fv3⟩ := hF.vecs
  obtain ⟨cc1, cc2, cc3, cc4, oc1, oc2, lc1, lc2⟩ := hF.cacheCtrl
  obtain ⟨ot1, ot2, lt1, lt2⟩ := hF.tabs
  have hev : x.events.cap = 0 := BitVec.eq_of_toNat_eq (eqW hseg.events.1 fv1)
  have hfx : x.fixups.cap = 0 := BitVec.eq_of_toNat_eq (eqW hseg.fixups.1 fv2)
  have hpd : x.pending.cap = 0 := BitVec.eq_of_toNat_eq (eqW hseg.pending.1 fv3)
  have hoe : x.overCtrl = e := BitVec.eq_of_toNat_eq (eqW hseg.overlay.hdr.ptr oc1)
  have hom : x.over.mask = 0 := eqW hseg.overlay.hdr.mask (mv (o := 120) (k := 8) oc2)
  have hoi : x.over.items = 0 := eqW hseg.overlay.hdr.items (mv (o := 120) (k := 24) ot2)
  have hle : x.linkCtrl = e := BitVec.eq_of_toNat_eq (eqW hseg.links.hdr.ptr lc1)
  have hlm : x.links.mask = 0 := eqW hseg.links.hdr.mask (mv (o := 152) (k := 8) lc2)
  have hli : x.links.items = 0 := eqW hseg.links.hdr.items (mv (o := 152) (k := 24) lt2)
  obtain ⟨ts, mp, hT, hts⟩ := hst
  have hxm : x.seeds.mask = ts.mask := by rw [← hts]; rfl
  -- the run's six empty tables of rows
  have rowsAt : ∀ t < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * t)) ⟨⟨0#64, 8#64⟩, [], 0⟩ := by
    intro t ht
    obtain ⟨w0, w8, w16, w24⟩ := hF.rows t ht
    have m : ∀ {k v : Nat}, WordAt d (ra + BitVec.ofNat 64 (48 + 32 * t + k)) 8 v →
        WordAt d (ra + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 k) 8 v := fun h ↦ by
      rwa [add_ofNat_add]
    refine ⟨⟨w0, m (k := 8) ?_, m (k := 16) ?_, Nat.zero_le _⟩, fun i hi ↦ absurd hi (by simp),
      m (k := 24) ?_, fun i hi ↦ absurd hi (by simp), fun i hi ↦ absurd hi (by simp), by decide,
      by decide, by decide, fun _ h ↦ absurd h List.not_mem_nil⟩
    · rw [show 48 + 32 * t + 8 = 56 + 32 * t by omega]; exact w8
    · rw [show 48 + 32 * t + 16 = 64 + 32 * t by omega]; exact w16
    · rw [show 48 + 32 * t + 24 = 72 + 32 * t by omega]; exact w24
  refine ⟨hs, es, hc, pcs, x, ⟨x, ⟨e, emptyHT (fun _ ↦ (0 : UInt64)) (0 : UInt32)⟩, []⟩,
    fun _ ↦ ⟨⟨0#64, 8#64⟩, [], 0⟩, [], hrun, hseg, ?_, ?_, ?_⟩
  · exact {
      hx := rfl
      seedsGen := by
        rw [← hts]
        refine genTable_of_seedTable hT fun hm ↦ hsm _ ?_
        unfold seedBlock
        simp only [hxm, hm, ↓reduceIte]
        exact List.mem_singleton_self _
      overGen := genTable_empty hseg.overlay.hdr.ptr (mv (o := 120) (k := 8) oc2)
        (mv (o := 120) (k := 16) ot1) (mv (o := 120) (k := 24) ot2) (by rw [hoe]; exact hal)
        (by rw [hoe]; exact hby) hom hoi hoc x.over.key (fun _ ↦ rfl) (Vector.replicate 44 0)
      linksGen := genTable_empty hseg.links.hdr.ptr (mv (o := 152) (k := 8) lc2)
        (mv (o := 152) (k := 16) lt1) (mv (o := 152) (k := 24) lt2) (by rw [hle]; exact hal)
        (by rw [hle]; exact hby) hlm hli hlc (fun i ↦ UInt32.ofNat (x.links.key i))
        (fun i ↦ by simpa using hlk i) (Vector.replicate 28 0)
      cache := ⟨rawTable_empty _ _ cc1 (mv (o := 192) (k := 8) cc2) (mv (o := 192) (k := 16) cc3)
        (mv (o := 192) (k := 24) cc4) hal hby, fun _ ↦ none, emptyHT_rep _ _ _,
        fun k ↦ by simp [hcache]⟩
      pending := fun i hi ↦ absurd hi (by simp [hpend])
      nbump := by rw [hnb]; exact hF.nbump
      linkVecs := by
        have hnf : ∀ i, ¬ (x.links.ctrl i).toNat < 0x80 := fun i ↦ by rw [hlc i]; decide
        refine ⟨fun _ ↦ ⟨0#64, 8#64⟩, ?_, fun i _ hf ↦ absurd hf (hnf i)⟩
        simp [linkBlocks, hnf]
      rows := rowsAt
      counts := fun t _ ↦ by simp [hrows]
      prof := hF.prof
      lanes := ⟨⟨0#64, 8#64⟩, ⟨hF.lanes.1, hF.lanes.2.1, hF.lanes.2.2, Nat.zero_le _⟩,
        by simp [VecHdr.block], fun j hj ↦ absurd hj (by simp), by simp⟩ }
  · simp [heapBlocks, SegHdrs.blocks, VecHdr.block, hev, hfx, hpd, hom, hlm, HashTable.block,
      rowBlocks, RowTable.blocks, emptyHT]
  · have hif : ∀ {P : Prop} [Decidable P] {c c' : BitVec 64}, c ∈ (if P then [c'] else []) →
        (P → c' = e) → c = e := by
      intro P _ c c' h1 h2
      split at h1
      · rename_i hP; rw [List.mem_singleton.1 h1]; exact h2 hP
      · cases h1
    intro c hc' p hp
    have : c = e := by
      simp only [emptyCtrls, List.mem_append] at hc'
      rcases hc' with ((h1 | h1) | h1) | h1
      · exact hif h1 hsc
      · exact hif h1 fun _ ↦ hoe
      · exact hif h1 fun _ ↦ hle
      · exact hif h1 fun _ ↦ rfl
    subst this
    exact hro p hp

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
