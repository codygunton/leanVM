module

public import ProverAsm.Layout.FillJob.Inv
public import ProverX64V3Clmul.Shim.Absorb
public import ProverX64V3Clmul.Shim.Start.EntryJumpTables

/-!
# The data `start` and its callees read, from the loaded image

`StartStatics` (`Shim/Start/Statics.lean`) at the entry, field by field:

- the jump tables: `jumpTables_of_image` (`EntryJumpTables.lean`);
- `clmul`'s and `keccak_f`'s tables (`startTables_mem`), the width table (`utf8Width_mem`), the pools
  (`startPools_of_image`), the empty table and its group (`emptyTable_of_image`), the vtable slot of `TABLES`'
  initializer (`gPowInitVtable_of_image`): tables of the image (`ImageData`);
- where they lie: each region is one of the image's (`staticRegions_image`), placed by `EntryCtx.place`;
- in memory that agrees on their regions: `staticsContent_agree`.

One fact is not the image's: `TABLES` built or not (`GPowTablesAt`), and where its buffers lie (`GPowPlaced`).
`TABLES` is a static an earlier call may have built, so `ImageData` does not state its bytes; the end
statements' `StaticsOk` does (`gPowPlaced_of_entryImg`).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverAsm.Statement.Build.X64 (GPowTablesAt GPowInitVtableAt gPowBlocks gPowInitVtableLabel
  gPowInitLabel gPowTablesLabel)
open ProverX64V3Clmul.Execute.ExecOnce (mem_constants mem_relro inRo_relro inRo_relroAt inRo_table
  emptyGroup_mem emptyTable_relro relro_sym relro_bytes vtHead RelroNear InRo InImage EntryCtx)

@[expose] public section

/-! ## The tables in the image -/

private theorem startTables_pos : ∀ ts ∈ [ProverAsm.Statement.Bus.clmulRodata,
    ProverAsm.Statement.Keccak.keccakFTables], ∀ t ∈ ts, 0 < t.2.length := by
  decide +kernel

/-- `clmul`'s and `keccak_f`'s tables. -/
theorem startTables_mem {ts : List (Label × List UInt8)}
    (hts : ts ∈ [ProverAsm.Statement.Bus.clmulRodata, ProverAsm.Statement.Keccak.keccakFTables])
    {t : Label × List UInt8} (ht : t ∈ ts) : t ∈ proverRodata ∧ 0 < t.2.length := by
  refine ⟨?_, startTables_pos ts hts t ht⟩
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl
  · exact ⟨ProverAsm.Statement.Bus.clmulRodata, List.mem_of_getElem? (i := 4) rfl, ht⟩
  · exact ⟨ProverAsm.Statement.Keccak.keccakFTables, List.mem_of_getElem? (i := 11) rfl, ht⟩

/-- `from_utf8`'s width table. -/
theorem utf8Width_mem : (utf8WidthLabel, utf8WidthBytes) ∈ proverRodata :=
  mem_constants (by decide +kernel)

private theorem startPools_list : ∀ t ∈ rehashPools ++ insertPools ++ decodeHintPools,
    t ∈ proverConstants := by
  decide +kernel

/-- The constant pools of `reserve_rehash`, `insert` and `decode_hint`. -/
theorem startPools_mem {t : Label × List UInt8}
    (ht : t ∈ rehashPools ++ insertPools ++ decodeHintPools) : t ∈ proverRodata :=
  mem_constants (startPools_list t ht)

/-- The vtable of `TABLES`' initializer, 40 bytes: its closure at `32`. -/
theorem gPowInitVt_relro : ∃ once : Label,
    (gPowInitVtableLabel, [RelroItem.bytes vtHead, .sym once, .sym gPowInitLabel]) ∈ proverRelro :=
  ⟨_, mem_relro (i := 2) (j := 30) (L := proverRelro2) rfl rfl⟩

/-- `TABLES` is one of the program's statics, 56 bytes. -/
theorem gPowTables_data : ∃ t ∈ proverData, t.1 = gPowTablesLabel ∧
    (t.2.map RelroItem.size).sum = 56 := by
  decide +kernel

/-- `KEYS`' `tls_index` is one of the program's. -/
theorem keysTlsIndex_mem : keysTlsIndexLabel ∈ tlsIndexSyms := by decide +kernel

/-! ## The regions -/

section Regions

variable [Kraken.Labels]

private theorem startRo_pos : ∀ r ∈ startRo, 0 < r.2 := by
  intro r hr
  have h : (startRo.map Prod.snd).all (fun n ↦ decide (0 < n)) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp h r.2 (List.mem_map_of_mem (f := Prod.snd) hr))

/-- `TABLES`' 56 bytes are one of the image's regions. -/
theorem tablesRegion_image : InImage ProgramNew.tablesRegion := by
  obtain ⟨t, ht, hl, hn⟩ := gPowTables_data
  refine ⟨Nat.succ_pos 55, ProgramNew.tablesRegion, ?_, 0, Nat.le_of_eq (Nat.zero_add _),
    (BitVec.add_zero _).symm⟩
  unfold imageRegions ProgramNew.tablesRegion
  rw [← hl, ← hn]
  exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) ht)

/-- The read-only data of `startRo` lie in the read-only or the relocated tables. -/
theorem startRo_inRo {r : BitVec 64 × Nat} (hr : r ∈ startRo) : InRo r :=
  ⟨startRo_pos r hr, r, startRo_ro r hr, 0, Nat.le_of_eq (Nat.zero_add _), (BitVec.add_zero _).symm⟩

/-- `clmul`'s and `keccak_f`'s tables lie in the read-only tables. -/
theorem startTable_inRo {ts : List (Label × List UInt8)}
    (hts : ts ∈ [ProverAsm.Statement.Bus.clmulRodata, ProverAsm.Statement.Keccak.keccakFTables])
    {r : BitVec 64 × Nat} (hr : r ∈ ProverAsm.Statement.tableRegions ts) : InRo r := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm, h0⟩ := startTables_mem hts ht
  exact inRo_table (l := t.1) (bs := t.2) hm rfl h0

/-- The vtable slot of `TABLES`' initializer lies in the relocated tables. -/
theorem gPowInitSlot_inRo : InRo (addrOf gPowInitVtableLabel + 32#64, 8) := by
  obtain ⟨once, h⟩ := gPowInitVt_relro
  exact inRo_relroAt (N := 40) (o := 32) (w := 8) h rfl (by decide) (by decide)

/-- **A region of the data `start` and its callees read** lies in the read-only or the relocated tables, but `TABLES`
and `KEYS`' `tls_index`. -/
theorem staticRegions_ro {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) :
    InRo r ∨ r = ProgramNew.tablesRegion ∨ r = (addrOf keysTlsIndexLabel, 16) := by
  unfold staticRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact .inl (startTable_inRo (List.mem_cons_of_mem _ List.mem_cons_self) hr)
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact .inl (startTable_inRo List.mem_cons_self hr)
  rcases List.mem_append.mp hr with hr | hr
  · exact .inl (startRo_inRo hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl gPowInitSlot_inRo
    · exact .inr (.inr rfl)

/-- `KEYS`' `tls_index` is one of the image's regions. -/
theorem keysIdx_image : InImage (addrOf keysTlsIndexLabel, 16) :=
  ⟨Nat.succ_pos 15, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem keysTlsIndex_mem)))), 0,
    Nat.le_of_eq (Nat.zero_add _), (BitVec.add_zero _).symm⟩

/-- **Every region of the data `start` and its callees read is the image's.** -/
theorem staticRegions_image : ∀ r ∈ staticRegions, InImage r := fun r hr ↦ by
  rcases staticRegions_ro hr with h | rfl | rfl
  · exact h.image
  · exact tablesRegion_image
  · exact keysIdx_image

end Regions

/-! ## What they hold -/

/-- The image aligns the pools to 16 (`tableAlign`): `vmovdqa` reads them. -/
private theorem startPools_align : ∀ p ∈ rehashPools ++ insertPools ++ decodeHintPools,
    ProverAsm.Statement.tableAlign p.1 = 16 := by
  decide +kernel

section Content

variable {σ : RtState} {m : MachineData} {stackSize unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {objs₀ : List (BitVec 64 × Nat)}

/-- **The constant pools**: their bytes, 16-aligned. -/
theorem startPools_of_image [Kraken.Labels] (hI : ImageData m) :
    HashTable.PoolsAt m.dmem (rehashPools ++ insertPools ++ decodeHintPools) :=
  fun p hp ↦ by
    have h : (addrOf p.1).toNat % ProverAsm.Statement.tableAlign p.1 = 0 :=
      (hI.1 _ (startPools_mem hp)).2
    rw [startPools_align p hp] at h
    exact ⟨(hI.1 _ (startPools_mem hp)).1, h⟩

/-- **The empty hash table** `start` copies, and its group of sixteen `EMPTY` bytes. -/
theorem emptyTable_of_image [Kraken.Labels] (hI : ImageData m) : EmptyTableAt m.dmem := by
  have ht := hI.2 _ emptyTable_relro
  have h0 := relro_sym (k := 0) (o := 0) ht rfl rfl
  rw [BitVec.add_zero] at h0
  have hg := hI.1 _ emptyGroup_mem
  have ha : (addrOf emptyGroupLabel).toNat % ProverAsm.Statement.tableAlign emptyGroupLabel = 0 := hg.2
  rw [show ProverAsm.Statement.tableAlign emptyGroupLabel = 16 by decide +kernel] at ha
  exact ⟨h0, relro_bytes (k := 1) (o := 8) ht rfl rfl, hg.1, ha⟩

/-- **The vtable of `TABLES`' initializer** holds its closure. -/
theorem gPowInitVtable_of_image [Kraken.Labels] (hI : ImageData m)
    (h : EntryCtx σ m stackSize unit R buf cap objs₀) : GPowInitVtableAt m.dmem := by
  obtain ⟨once, hv⟩ := gPowInitVt_relro
  exact ⟨relro_sym (k := 2) (o := 32) (hI.2 _ hv) rfl rfl,
    (h.place (inRo_relro (N := 40) (w := 40) hv rfl (by decide) (by decide)).image).noWrap⟩

/-- **What the data hold at the entry**: from the image, but `TABLES`. -/
theorem staticsContent_of_image [Host] (hI : ImageData m) (hN : RelroNear)
    (h : EntryCtx σ m stackSize unit R buf cap objs₀) (hG : GPowTablesAt σ m.dmem) :
    StaticsContent σ m.dmem := by
  have J := (jumpTables_of_image hI h.img.1 hN).1
  exact ⟨hG, gPowInitVtable_of_image hI h, fun ts hts t ht ↦ hI.1 t (startTables_mem hts ht).1,
    J.hints, J.decodeHint, J.decodeHintErr, J.rhintDrop, compiledDropJt_of_image hI h.img.1 hN,
    J.decodeOp, J.programNew, hI.1 _ utf8Width_mem, startPools_of_image hI, emptyTable_of_image hI⟩

end Content

/-! ## In memory that agrees on them -/

section Agree

variable {σ : RtState} {d d' : DataMem}

/-- A relative jump table reads its own bytes. -/
theorem relJtAt_agree [Kraken.Labels] {jt : Label} {targets : List Label} (h : RelJtAt d jt targets)
    (hag : ∀ i < 4 * targets.length, d'.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 i)) : RelJtAt d' jt targets := by
  obtain ⟨hm, hnw, he⟩ := h
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact hm i hi, hnw, fun j hj ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := he j hj
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  have hi4 : i < 4 := by simpa using hi
  rw [ProverAsm.Runtime.add_ofNat_add, hag _ (by omega), ← ProverAsm.Runtime.add_ofNat_add]
  exact hb i hi

/-- The hint map's jump table is the relative jump table at its label. -/
theorem hintsJtAt_iff [Kraken.Labels] : HintsJtAt d ↔ RelJtAt d hintsJtLabel hintsJtTargets := by
  have e : 4 * hintsJtTargets.length = 64 := by decide
  constructor
  · rintro ⟨hm, hnw, he⟩
    exact ⟨by rw [e]; exact hm, by rw [e]; exact hnw, fun j hj ↦ he j (show j < 16 from hj)⟩
  · rintro ⟨hm, hnw, he⟩
    rw [e] at hm hnw
    exact ⟨hm, hnw, fun j hj ↦ he j (show j < hintsJtTargets.length from hj)⟩

/-- `decode_op`'s jump table reads its own bytes. -/
theorem decodeOpTableAt_agree [Host] {k : Nat} (h : DecodeOp.TableAt d k)
    (hag : ∀ i < 24, d'.get? (DecodeOp.tab + BitVec.ofNat 64 i) =
      d.get? (DecodeOp.tab + BitVec.ofNat 64 i)) : DecodeOp.TableAt d' k := by
  obtain ⟨hm, hnw, he⟩ := h
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact hm i hi, hnw, fun j hj ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := he j hj
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  have hi4 : i < 4 := by simpa using hi
  rw [ProverAsm.Runtime.add_ofNat_add, hag _ (by omega), ← ProverAsm.Runtime.add_ofNat_add]
  exact hb i hi

/-- The empty table reads its 32 bytes and its group's 16. -/
theorem emptyTableAt_agree [Kraken.Labels] (h : EmptyTableAt d)
    (ht : ∀ i < 32, d'.get? ((Kraken.label! emptyTableLabel).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! emptyTableLabel).toBitVec + BitVec.ofNat 64 i))
    (hg : ∀ i < 16, d'.get? ((Kraken.label! emptyGroupLabel).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! emptyGroupLabel).toBitVec + BitVec.ofNat 64 i)) : EmptyTableAt d' := by
  obtain ⟨h0, h8, hb, ha⟩ := h
  refine ⟨ProverAsm.Runtime.WordAt.of_agree h0 fun i hi ↦ ht i (by omega), fun i hi ↦ ?_,
    fun i hi ↦ (hg i (by rwa [List.length_replicate] at hi)).trans (hb i hi), ha⟩
  have hi24 : i < 24 := by rwa [List.length_replicate] at hi
  refine Eq.trans ?_ (h8 i hi)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ht (8 + i) (by omega)

/-- **What the data hold, in memory that agrees on their regions** and on `TABLES`' buffers. -/
theorem staticsContent_agree [Host] (h : StaticsContent σ d)
    (hag : AgreeOn d d' (staticsIn d)) : StaticsContent σ d' := by
  obtain ⟨hG, hV, hT, h11, h180, h181, h12, h191, h20, hP, hU, hC, hE⟩ := h
  have ro : ∀ {r : BitVec 64 × Nat}, r ∈ startRo → ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) := fun hr ↦
    hag _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr))))
  have ro1 : ∀ {l : Label} {n k : Nat}, ((Kraken.label! l).toBitVec, n) ∈ startRo → k = n → ∀ i < k,
      d'.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) =
        d.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) := fun hr hk i hi ↦
    ro hr i (Nat.lt_of_lt_of_eq hi hk)
  have own : ∀ {r : BitVec 64 × Nat}, r ∈ [ProgramNew.tablesRegion,
      (addrOf gPowInitVtableLabel + 32#64, 8), (addrOf keysTlsIndexLabel, 16)] → ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) := fun hr ↦
    hag _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr))))
  refine ⟨hG.transfer hG.1 (ProverAsm.Contract.Layout.gPowBlocks_live hG.2) fun p hp ↦ ?_,
    ⟨ProverAsm.Runtime.WordAt.of_agree hV.1 (own (List.mem_cons_of_mem _ List.mem_cons_self)), hV.2⟩,
    fun ts hts t ht ↦ ⟨fun i hi ↦ Eq.trans ?_ ((hT ts hts t ht).1 i hi), (hT ts hts t ht).2⟩,
    hintsJtAt_iff.mpr (relJtAt_agree (hintsJtAt_iff.mp h11)
      (ro1 (n := 64) (by simp [startRo]) (by decide))),
    relJtAt_agree h180 (ro1 (n := 64) (by simp [startRo]) (by decide)),
    relJtAt_agree h181 (ro1 (n := 64) (by simp [startRo]) (by decide)),
    relJtAt_agree h12 (ro1 (n := 64) (by simp [startRo]) (by decide)),
    relJtAt_agree h191 (ro1 (n := 4 * ProgramNew.compiledDropJt.2.length) (by simp [startRo]) rfl),
    fun k hk ↦ decodeOpTableAt_agree (h20 k hk) (ro1 (n := 24) (by simp [startRo]) (by decide)),
    fun t ht ↦ relJtAt_agree (hP t ht) (ro (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun t : Label × List Label ↦
        ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ht)))),
    ⟨fun i hi ↦ (ro1 (n := 256) (by simp [startRo]) (by decide +kernel) i hi).trans (hU.1 i hi), hU.2⟩,
    fun p hp ↦ ⟨fun i hi ↦ (ro (List.mem_append_right _
      (List.mem_map_of_mem (f := fun p : Label × List UInt8 ↦
        ((Kraken.label! p.1).toBitVec, p.2.length)) hp)) i hi).trans ((hC p hp).1 i hi), (hC p hp).2⟩,
    emptyTableAt_agree hE (ro1 (n := 32) (by simp [startRo]) rfl) (ro1 (n := 16) (by simp [startRo]) rfl)⟩
  · rcases hp with hp | ⟨b, hb, hp⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
      exact own List.mem_cons_self i hi
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
      exact hag b (List.mem_append_right _ hb) i hi
  · have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ ProverAsm.Statement.tableRegions ts :=
      List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
        ((Kraken.label! t.1).toBitVec, t.2.length)) ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl
    · exact hag _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))) i hi
    · exact hag _ (List.mem_append_left _ (List.mem_append_right _ hr)) i hi

end Agree

/-! ## The statics at an entry -/

section Entry

variable {σ : RtState} {m : MachineData} {stackSize unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {objs₀ objs : List (BitVec 64 × Nat)}

/-- **`TABLES` at an entry**: built or not, its buffers off the GOT slots and the call's objects. -/
structure GPowPlaced [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) : Prop where
  tables : GPowTablesAt σ m.dmem
  got : ∀ b ∈ gPowBlocks m.dmem, GotApart b.1 b.2
  off : ∀ b ∈ gPowBlocks m.dmem, ∀ p, InRange b.1 b.2 p → ¬ CallObjects m stackSize unit R buf cap p

/-- **`TABLES` from the end statements' premise**: `StaticsOk` states it, its buffers in the statics' memory
`M`, which is off the GOT slots (`StaticsMemSafe`) and the call's objects. -/
theorem gPowPlaced_of_entryImg [Kraken.Labels] {tb cell : BitVec 64} {off : Nat}
    {L : ScratchList} {M Lv : BitVec 64 → Prop} (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) :
    GPowPlaced σ m stackSize unit R buf cap := by
  obtain ⟨-, hS, hO, hM, -⟩ := hE
  obtain ⟨-, -, hG, ⟨hB, -⟩, -⟩ := hS
  exact
    { tables := hG
      got := fun b hb l hl i hi hin ↦ (hM _ (hB _ ⟨b, hb, hin⟩)).2.1 l hl i hi (by
        unfold InRange
        rw [BitVec.sub_self]
        decide)
      off := fun b hb p hp hc ↦ hO p hc (hB p ⟨b, hb, hp⟩) }

/-- **`StartStatics` at an entry**, for any objects `objs` inside the call's (one may be empty): from the
image's bytes and place, its relative words near their tables, and `TABLES`. -/
theorem startStatics_of_image [Host] (hI : ImageData m) (hN : RelroNear)
    (h : EntryCtx σ m stackSize unit R buf cap objs₀) (hG : GPowPlaced σ m stackSize unit R buf cap)
    (hobj : ∀ o ∈ objs, ∀ p, InRange o.1 o.2 p → CallObjects m stackSize unit R buf cap p) :
    StartStatics σ m.dmem (stackRegion m stackSize) objs := by
  have hc := staticsContent_of_image hI hN h hG.tables
  have off : ∀ {p}, ¬ CallObjects m stackSize unit R buf cap p →
      ¬ InRange (stackRegion m stackSize).1 (stackRegion m stackSize).2 p ∧
        ∀ o ∈ objs, ¬ InRange o.1 o.2 p := fun hp ↦
    ⟨fun hs ↦ hp (.inr (.inr (.inr hs))), fun o ho hin ↦ hp (hobj o ho _ hin)⟩
  refine ⟨hc, fun d' ↦ staticsContent_agree hc, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · have hi := staticRegions_image r hr
      have hP := h.place hi
      exact ⟨hP.noWrap, hP.got, fun i hlt ↦ off (h.img.2.1 _ (inImage_byte hi hlt))⟩
    · have hl := ProverAsm.Contract.Layout.gPowBlocks_live hG.tables.2 r hr
      exact ⟨(h.live.2.2 r hl).2.1, hG.got r hr, fun i hlt ↦
        off (hG.off r hr _ (ProverAsm.Runtime.inRange_add hlt))⟩
  · rcases List.mem_append.mp hr with hr | hr
    · have hP := h.place (staticRegions_image r hr)
      exact ⟨hP.mapped, hP.own⟩
    · have hl := ProverAsm.Contract.Layout.gPowBlocks_live hG.tables.2 r hr
      exact ⟨(h.live.2.2 r hl).1, h.live.1 r hl⟩

/-- **`EntryHyp.statics`**, from the end statements' premises on the image (`EntryImg`), the live blocks
(`RtPre`'s), the stack and the input, and the relative words near their tables (`RelroNear`, open). The
buffer's capacity may be `0`. -/
theorem entryStatics_of_image [Host] {c : Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64}
    {off : Nat} {L : ScratchList} {M Lv : BitVec 64 → Prop} (hI : ImageData c.m0) (hN : RelroNear)
    (hE : EntryImg tb cell off L M Lv (frameSize + c.S) 1 R c.buf c.cap c.σ₀ c.m0)
    (hL : LiveApart c.σ₀ c.m0.dmem) (hs : StackOk c.m0 (frameSize + c.S))
    (hin : ProverAsm.Statement.InputAt R c.m0.dmem c.inp x) :
    StartStatics c.σ₀ c.m0.dmem (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8) c.callObjs := by
  have h : EntryCtx c.σ₀ c.m0 (frameSize + c.S) 1 R c.buf c.cap [] :=
    ⟨hE.1, hL, hs, fun _ hq ↦ (List.not_mem_nil hq).elim⟩
  rw [← stackRegion_eq c]
  refine startStatics_of_image hI hN h (gPowPlaced_of_entryImg hE) fun o ho p hp ↦ ?_
  unfold Ctx.callObjs at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · rw [← stackRegion_eq c] at hp
    exact .inr (.inr (.inr hp))
  · exact .inl (inp_areas hin hp)
  · exact .inr (.inl hp)
  · refine .inr (.inr (.inl ?_))
    rw [Nat.one_mul]
    exact hp

end Entry

end

end ProverX64V3Clmul.Shim
