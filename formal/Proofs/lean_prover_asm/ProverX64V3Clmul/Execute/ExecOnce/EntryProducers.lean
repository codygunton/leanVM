module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics
public import ProverX64V3Clmul.Execute.SegRun.Frame
import ProverAsm.Heavy
import ProverAsm.Model.Hints.Equiv

/-!
# What `execute_once`'s callers give, from the entry's premises

One lemma for each open hypothesis that a callee's step takes and that the entry's image or statics give:

- `area_of_statics`, `const_area`: a region of the image, of `execute_once`'s own data or of the constants
  (`constRegs`) is an area of the entry (`Fr.Area`), from `ExecOnceStatics` at the call's stack;
- `hintConsts_of_statics`: `GPow::new`'s constants (the lookups, `FROBENIUS`) in memory that agrees with the entry's
  on `constRegs`;
- `planConsts_of_statics`: the constants of `Plan::new`'s closure, their bytes, apart and areas;
- `walkConsts_image`: what a walk's kit may read of the image (`walkConsts`) is among `segRunImageRegions`;
- `tls_apart`, `tlsOffStatics_of`: the `tls_index`es off a nonempty table and off the statics, from the bytes' form that
  `LoaderTls` states;
- `stackOffLive_of_entry`: no live block on the entry's stack;
- `dlogTable_of_entry`: `bounded_dlog`'s `TABLE` at the entry as `DlogTableAt` states it, off the stack.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Hints (DlogTableAt TableMem TableBuilt lookupLabels tableLabel tableBytes)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-! ## Areas from the statics -/

private theorem apart_swap {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at h ⊢
  omega

section Statics

variable [Host] {f : Fr} {objs : List Region}

/-- **The statics' regions are areas of the entry.** -/
theorem area_of_statics (h : ExecOnceStatics f.σ f.m0.dmem (stackRegion f.m0 (f.S + f.F)) objs) {r : Region}
    (hr : r ∈ staticRegions) : f.Area r.1 r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · have hw := h.noWrap r hr
    exact ⟨h.mapped r hr, hw, apart_swap (h.offStack r hr), fun i hi ↦ h.notOwned _ ⟨r, hr, inRange_of_lt hw hi⟩⟩
  · have hw := h.ro.noWrap r hr
    have hb : ∀ {bs : List UInt8}, BytesAt f.m0.dmem r.1 bs → bs.length = r.2 → Mapped f.m0.dmem r.1 r.2 :=
      fun hb hl i hi ↦ by rw [hb i (hl ▸ hi)]; rfl
    refine ⟨?_, hw, apart_swap (h.ro.offStack r hr), fun i hi ↦ h.ro.notOwned _ ⟨r, hr, inRange_of_lt hw hi⟩⟩
    simp only [execOnceRoRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hb h.ro.tmpl rfl
    · exact hb h.ro.key rfl
    · exact hb h.ro.pool.1 rfl
    · exact hb (h.ro.plan _ List.mem_cons_self).1 rfl
    · exact hb (h.ro.plan _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 rfl

omit [Host] in
/-- The constants the hints' functions read are among the image's regions. -/
theorem constRegs_image [Kraken.Labels] {r : Region} (hr : r ∈ constRegs) : r ∈ segRunImageRegions := by
  unfold segRunImageRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))

/-- A constant the hints' functions read is an area of the entry. -/
theorem const_area (h : ExecOnceStatics f.σ f.m0.dmem (stackRegion f.m0 (f.S + f.F)) objs) {r : Region}
    (hr : r ∈ constRegs) : f.Area r.1 r.2 :=
  area_of_statics h (List.mem_append_left _ (constRegs_image hr))

/-- **`GPow::new`'s constants** (`HintRo`'s fields): areas of the entry, the lookups 16-aligned, their bytes in every
memory that agrees with the entry's on `constRegs`. -/
theorem hintConsts_of_statics (h : ExecOnceStatics f.σ f.m0.dmem (stackRegion f.m0 (f.S + f.F)) objs) :
    (∀ l ∈ lookupLabels, f.Area (addrOf l) 16 ∧ (addrOf l).toNat % 16 = 0) ∧
      f.Area (addrOf Field.Inv.frobLabel) 6144 ∧
      ∀ d : DataMem, (∀ q, InRegions constRegs q → d.get? q = f.m0.dmem.get? q) →
        (∀ l ∈ lookupLabels, BytesAt d (addrOf l) Field.Inv.spillBytes) ∧
          Field.Inv.FrobeniusAt d (addrOf Field.Inv.frobLabel) := by
  have hl : ∀ l ∈ lookupLabels, (addrOf l, 16) ∈ constRegs := fun l hl ↦
    List.mem_append_left _ (List.mem_map_of_mem (f := fun l ↦ (addrOf l, 16)) hl)
  have hf : (addrOf Field.Inv.frobLabel, 6144) ∈ constRegs := List.mem_append_right _ List.mem_cons_self
  refine ⟨fun l h' ↦ ⟨const_area h (hl l h'), (h.image.lookups l h').2⟩, const_area h hf,
    fun d hd ↦ ⟨fun l h' i hi ↦ ?_, fun j hj ↦ Field.Inv.tableAt_of_same h.image.frob hj fun i hi ↦ ?_⟩⟩
  · exact (hd _ ⟨_, hl l h', inRange_of_lt (const_area h (hl l h')).2.1
      (by simpa [Field.Inv.spillBytes] using hi)⟩).trans ((h.image.lookups l h').1 i hi)
  · exact hd _ ⟨_, hf, inRange_of_lt (const_area h hf).2.1 hi⟩

/-- **The constants of `Plan::new`'s closure** at the entry: their bytes (`PlanConsts`), pairwise apart, each an
area. -/
theorem planConsts_of_statics (h : ExecOnceStatics f.σ f.m0.dmem (stackRegion f.m0 (f.S + f.F)) objs) :
    (WordAt f.m0.dmem (addrOf SegRun.Args.emptyTableLabel) 8 (addrOf SegRun.Args.emptyGroupLabel).toNat ∧
      BytesAt f.m0.dmem (addrOf SegRun.Args.emptyTableLabel + 8#64) (List.replicate 24 0) ∧
      BytesAt f.m0.dmem (addrOf SegRun.Args.emptyGroupLabel) (List.replicate 16 HashTable.ctrlEmpty) ∧
      (addrOf SegRun.Args.emptyGroupLabel).toNat % 16 = 0 ∧ HashTable.PoolsAt f.m0.dmem planPools) ∧
      Disjoint planRegions ∧ ∀ r ∈ planRegions, f.Area r.1 r.2 := by
  have hs := h.image.segRo
  have hg := hs.2.2.1 _ List.mem_cons_self
  refine ⟨⟨hs.2.1.1, fun i hi ↦ ?_, hg.1, hg.2, h.ro.plan⟩, h.ro.planDisj, fun r hr ↦ area_of_statics h ?_⟩
  · have hi' : i < 24 := by rwa [List.length_replicate] at hi
    have hb := WordAt.byte (hs.2.1.2 (i / 8) (by omega)) (i := i % 8) (Nat.mod_lt _ (by decide))
    rw [ProverAsm.Runtime.add_ofNat_add, show 8 * (i / 8 + 1) + i % 8 = 8 + i by omega, Nat.zero_div] at hb
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hb.trans (congrArg some (List.eq_of_mem_replicate (List.getElem_mem hi)).symm)
  · simp only [planRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hseg : ∀ {r}, r ∈ segRunRoRegions → r ∈ staticRegions := fun hr ↦ List.mem_append_left _ (by
      unfold segRunImageRegions
      exact List.mem_append_right _ (List.mem_append_left _ hr))
    rcases hr with rfl | rfl | rfl | rfl
    · exact hseg (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hseg (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    · exact List.mem_append_right _ (planPool_ro List.mem_cons_self)
    · exact List.mem_append_right _ (planPool_ro (List.mem_cons_of_mem _ List.mem_cons_self))

end Statics

/-- **What a walk's kit may read of the image** is among the image's regions: with a kit whose shared reads are the
plan's, the kits of the merges read nothing else. -/
theorem walkConsts_image [Kraken.Labels] {r : Region} (hr : r ∈ SegRun.walkConsts) : r ∈ segRunImageRegions := by
  unfold SegRun.walkConsts at hr
  unfold segRunImageRegions
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
      · exact List.mem_append_right _ (List.mem_append_right _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hr))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

/-! ## The `tls_index`es -/

section Tls

variable [Kraken.Labels] {σ : RtState} {d : DataMem}

/-- A `tls_index` is one of the image's regions. -/
theorem tls_region {l : Label} (hl : l ∈ tlsIndexSyms) :
    (addrOf l, 16) ∈ ProverAsm.Statement.tlsIndexRegions (tlsIndexSyms.map addrOf) :=
  List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (f := addrOf) hl)

/-- **A `tls_index` is apart from a region of the image**, not empty, that no byte of a `tls_index` is in. -/
theorem tls_apart (hS : ImageSafe σ d) {rs : List Region} (hrs : ∀ r ∈ rs, r ∈ imageRegions)
    (h : ∀ p, InRegions (ProverAsm.Statement.tlsIndexRegions (tlsIndexSyms.map addrOf)) p → ¬ InRegions rs p)
    {l : Label} (hl : l ∈ tlsIndexSyms) {r : Region} (hr : r ∈ rs) (h0 : 0 < r.2) :
    Apart (addrOf l) 16 r.1 r.2 := by
  have ht := tls_region hl
  have hw := (hS.1 (addrOf l, 16) 
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))))).2.1
  exact apart_of_disjoint hw (hS.1 r (hrs r hr)).2.1 (by decide) h0 fun i hi hin ↦
    h _ ⟨_, ht, ProverAsm.Runtime.inRange_add hi⟩ ⟨r, hr, hin⟩

omit [Kraken.Labels] in
private theorem data_pos : ∀ t ∈ proverData, 0 < (t.2.map RelroItem.size).sum := by
  decide +kernel

/-- **`TlsOffStatics`** from `LoaderTls`' second part, for the statics. -/
theorem tlsOffStatics_of (hS : ImageSafe σ d)
    (h : ∀ p, InRegions (ProverAsm.Statement.tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p) : TlsOffStatics := fun l hl r hr ↦ by
  refine tls_apart hS (rs := relroRegions proverData) (fun r hr ↦ ?_) h hl hr ?_
  · unfold imageRegions
    exact List.mem_append_right _ hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact data_pos t ht

end Tls

/-! ## The heap and `TABLE` at the entry -/

section Entry

variable [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M Lv : BitVec 64 → Prop}
  {stackSize unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {σ : RtState} {m : MachineData}

/-- **No live block is on the entry's stack.** -/
theorem stackOffLive_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hla : LiveApart σ m.dmem) (hst : StackOk m stackSize) :
    StackOffLive σ (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) := fun b hb ↦ by
  obtain ⟨-, -, -, -, hLv, hLs, -⟩ := hE
  obtain ⟨-, hn, -, -, hp, -⟩ := hla.2.2 b hb
  exact apart_of_disjoint hn (entryStack_noWrap hst) hp (Nat.succ_pos _) fun i hi hs ↦
    hLs _ hs (hLv b hb _ (ProverAsm.Runtime.inRange_add hi))

/-- A table of one item whose bytes `656` to `659` are the word `3`. -/
private def onceItem : List RelroItem → Bool
  | [.bytes bs] => decide (660 ≤ bs.length) &&
      (List.range 4).all fun i ↦ decide (bs.getD (656 + i) 0 = UInt8.ofNat (3 / 256 ^ i))
  | _ => false

omit [Kraken.Labels] in
private theorem onceItem_eq {is : List RelroItem} (h : onceItem is = true) : ∃ bs, is = [.bytes bs] ∧
    660 ≤ bs.length ∧ ∀ i < 4, bs.getD (656 + i) 0 = UInt8.ofNat (3 / 256 ^ i) := by
  unfold onceItem at h
  split at h
  · rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨_, rfl, h.1, fun i hi ↦ of_decide_eq_true (h.2 i (List.mem_range.mpr hi))⟩
  · cases h

omit [Kraken.Labels] in
private theorem table_once : ∃ t ∈ proverData, t.1 = tableLabel ∧ onceItem t.2 = true := by
  decide +kernel

/-- `TABLE` as the image holds it: its `Once` word is `3`. -/
private theorem once_of_fresh {d : DataMem} (h : Fresh d ProverAsm.Statement.Build.X64.dlogTableLabel) :
    WordAt d (addrOf tableLabel + BitVec.ofNat 64 656) 4 3 := by
  obtain ⟨⟨l, is⟩, ht, hl, ho⟩ := table_once
  have hR : RelroAt d (l, is) := h _ ht hl
  obtain ⟨bs, rfl, h1, h2⟩ := onceItem_eq ho
  obtain rfl : l = tableLabel := hl
  have hb := relro_bytes (k := 0) (o := 0) hR rfl rfl
  rw [BitVec.add_zero] at hb
  exact wordAt_of_bytes hb h1 (by decide) h2

/-- The blocks of a built `TABLE`, as `Hints` names them. -/
private def dlogHdr (h : ProverAsm.Statement.X64.GPowHdr) : ProverX64V3Clmul.Hints.GPowHdr :=
  ⟨h.cap, h.strides, ⟨h.index.slots, h.index.tags⟩, ⟨h.coarse.slots, h.coarse.tags⟩⟩

omit [Kraken.Labels] in
private theorem dlogHdr_blocks (h : ProverAsm.Statement.X64.GPowHdr) (t : ProverAsm.Model.Hints.GPow) :
    (dlogHdr h).blocks t = h.blocks t := rfl

omit [Kraken.Labels] in
private theorem dlogHdr_at {d : DataMem} {a : BitVec 64} {h : ProverAsm.Statement.X64.GPowHdr}
    {t : ProverAsm.Model.Hints.GPow} (H : ProverAsm.Statement.X64.GPowAt d a h t) :
    ProverX64V3Clmul.Hints.GPowAt d a (dlogHdr h) t := H

/-- **`TABLE` built**, as `Hints` states it: the constants are apart from every live block. -/
private theorem built_of {objs : List Region} (hC : EntryCtx σ m stackSize unit R buf cap objs)
    {h : ProverAsm.Statement.X64.GPowHdr} (hD : DlogBuilt σ m.dmem h) : TableBuilt σ m.dmem (dlogHdr h) := by
  obtain ⟨-, hG, hg, hB, hdj⟩ := hD
  have e : ProverAsm.Model.Hints.babyTable = ProverAsm.Model.Hints.dlogBaby := ProverAsm.Model.Hints.babyTable_def
  unfold TableBuilt
  rw [e, ProverAsm.Model.Hints.giantStep_eq, dlogHdr_blocks]
  exact ⟨dlogHdr_at hG, hg, hB, hdj, fun r hr ↦
    ⟨fun l hl ↦ (hC.place (lookup_ro hl).image).offLive r (hB r hr).1,
      (hC.place frob_ro.image).offLive r (hB r hr).1⟩⟩

/-- **`bounded_dlog`'s `TABLE` at the entry**, fresh or built by an earlier call, its bytes and its blocks off the
entry's stack. -/
theorem dlogTable_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hla : LiveApart σ m.dmem) (hst : StackOk m stackSize) :
    ∃ dt, DlogTableAt σ m.dmem dt ∧ ∀ p, TableMem dt p →
      ¬ InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p := by
  have hC : EntryCtx σ m stackSize unit R buf cap [] := ⟨hE.1, hla, hst, fun _ h ↦ absurd h List.not_mem_nil⟩
  have hT : (addrOf tableLabel, tableBytes) ∈ imageRegions := by
    unfold imageRegions
    exact List.mem_append_right _ table_data
  obtain ⟨hmap, hnw, hgot, hoff⟩ := hE.1.1.1 _ hT
  have hno : NotOwned σ [(addrOf tableLabel, tableBytes)] := fun p ⟨r, hr, hp⟩ ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
    exact (hoff i hi).1
  have hs : ∀ p, InRange (addrOf tableLabel) tableBytes p →
      ¬ InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p := fun p hp h ↦
    hE.1.2.1 p ⟨_, hT, hp⟩ (Or.inr (Or.inr (Or.inr h)))
  rcases hE.2.1.2.2.2.2.1 with hf | ⟨h, hD, -⟩
  · exact ⟨none, ⟨hmap, hnw, hno, hgot, once_of_fresh hf⟩, fun p hp ↦ hp.elim (hs p) fun ⟨_, h, _⟩ ↦ nomatch h⟩
  · have hb := built_of hC hD
    refine ⟨some (dlogHdr h), ⟨hmap, hnw, hno, hgot, hD.1, hb⟩, fun p hp ↦ hp.elim (hs p) ?_⟩
    rintro ⟨h', e, b, hb', hin⟩
    cases e
    exact fun hs' ↦ hE.2.2.2.2.2.1 p hs' (hE.2.2.2.2.1 b (hb.2.2.1 b hb').1 p hin)

#guard_axioms dlogTable_of_entry

end Entry

end

end ProverX64V3Clmul.Execute.ExecOnce
