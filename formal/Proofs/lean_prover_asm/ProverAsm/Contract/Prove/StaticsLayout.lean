module

public import ProverAsm.Contract.Prove.ProveStatics
public import ProverAsm.Bus.X64.LayoutOf.Image
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.PoolsApart
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# What `layout_of` reads of the image, from `ProveStatics`

`ProveStatics.layoutOfImage`: at a call of `prove_execution` the image holds what `layout_of` and its callees read
(`LayoutOfImage`): the constants as bytes, the slice tables' relocated pointers and lengths, the `dyn Table` vtables'
`count_columns` slots, `value_column`'s jump table and `stack_offsets`' constant pools.

Beside `ProveStatics` it takes:

- `hno`: the runtime owns no byte of the read-only data (`ProveState`);
- `har`: the caller's areas are apart from it.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Bus (oneLabel genLabel wordsLE keccakHeadLabel jumpColumnsLabel derefColumnsLabel
  setColumnsLabel arithColumnsLabel towerLanesLabel keccakHeadNames jumpColumnNames derefColumnNames setColumnNames
  arithColumnNames towerLanesSlices)
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Execute.ExecOnce (relro_sym relro_bytes)
open ProverAsm.Bus.X64.LayoutTables (RefTableAt ConstsAt strRefs valueColumnRodata vcRodata_pos)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (PoolsAt poolWords labelAddr stackOffsetsGot pools_pairwise_apart)

public section

/-! ## The image's lists -/

/-- The slice tables `layout_of` reads, each with its slices' labels and lengths. -/
@[expose] def sliceTables : List (Label × List (Label × Nat)) :=
  [(keccakHeadLabel, strRefs keccakHeadNames), (jumpColumnsLabel, strRefs jumpColumnNames),
    (derefColumnsLabel, strRefs derefColumnNames), (setColumnsLabel, strRefs setColumnNames),
    (arithColumnsLabel, strRefs arithColumnNames),
    (towerLanesLabel, towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16))]

private theorem sliceTables_labels : sliceTables.map (·.1) = sliceLabels := rfl

/-- The relocated table at place `j` of the `i`th of `proverRelro`'s five lists. One entry is read, not the whole
image's lists. -/
private def relroAt (i j : Nat) : Option (Label × List RelroItem) :=
  ([proverRelro0, proverRelro1, proverRelro2, proverRelro3, proverRelro4][i]?).bind (·[j]?)

private theorem relroAt_mem {i j : Nat} {t : Label × List RelroItem} (h : relroAt i j = some t) : t ∈ proverRelro := by
  obtain ⟨L, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  rw [proverRelro, List.mem_flatten]
  exact ⟨L, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

/-- Some relocated table of the image has the label `l` and items that satisfy `ok`. -/
private def Listed (l : Label) (ok : List RelroItem → Bool) : Prop :=
  ∃ is, (l, is) ∈ proverRelro ∧ ok is = true

private theorem listed_of {l : Label} {ok : List RelroItem → Bool} (i j : Nat)
    (h : ((relroAt i j).any fun t ↦ decide (t.1 = l) && ok t.2) = true) : Listed l ok := by
  obtain ⟨t, ht, hx⟩ := (Option.any_eq_true _ _).mp h
  rw [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨rfl, hx⟩ := hx
  exact ⟨t.2, relroAt_mem ht, hx⟩

/-- The items `is` are the slices `refs`: a label's address, then the length. -/
private def refsOk (is : List RelroItem) (refs : List (Label × Nat)) : Bool :=
  decide ((is.map RelroItem.size).sum = 16 * refs.length) && (List.range refs.length).all fun i ↦
    let r := refs.getD i ("", 0)
    decide (is[2 * i]? = some (.sym r.1) ∧ ((is.take (2 * i)).map RelroItem.size).sum = 16 * i ∧
      is[2 * i + 1]? = some (.bytes (LeanVM.Protocol.KeccakHash.wordBytes r.2.toUInt64)) ∧
      ((is.take (2 * i + 1)).map RelroItem.size).sum = 16 * i + 8 ∧ r.2 < 2 ^ 64)

private theorem slices_ok : ∀ t ∈ sliceTables, Listed t.1 fun is ↦ refsOk is t.2 := by
  simp only [sliceTables, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨listed_of 2 29 (by decide +kernel), listed_of 2 25 (by decide +kernel), listed_of 2 28 (by decide +kernel),
    listed_of 2 24 (by decide +kernel), listed_of 2 26 (by decide +kernel), listed_of 2 27 (by decide +kernel)⟩

/-- The items `is` have the address of `s` at the offset `o`. -/
private def symAtOff (o : Nat) (s : Label) (is : List RelroItem) : Bool :=
  (List.range is.length).any fun k ↦ decide (is[k]? = some (.sym s) ∧ ((is.take k).map RelroItem.size).sum = o)

private theorem vtables_ok : ∀ v ∈ Build.X64.tableVtables,
    Listed v.vtable (symAtOff Build.X64.tableCountColumns v.countColumns) := by
  simp only [Build.X64.tableVtables, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨listed_of 4 2 (by decide +kernel), listed_of 4 2 (by decide +kernel), listed_of 4 3 (by decide +kernel),
    listed_of 4 4 (by decide +kernel), listed_of 4 6 (by decide +kernel), listed_of 4 7 (by decide +kernel)⟩

private theorem mem_rodata {i : Nat} {L : List (Label × List UInt8)} {t : Label × List UInt8}
    (hL : [ProverAsm.Statement.Bus.balanceRodata, Build.X64.blockLanesTables, Build.X64.buildTables,
      ProverAsm.Statement.Whir.X64.calleeTables, ProverAsm.Statement.Bus.clmulRodata, commitTables,
      ProverAsm.Statement.Keccak.firstNonceTables, ProverAsm.Statement.Bus.flushesArithRodata,
      ProverAsm.Statement.Bus.flushesRodata, ProverAsm.Statement.Whir.X64.foldRowsTables,
      ProverAsm.Statement.Keccak.hashManyTables, ProverAsm.Statement.Keccak.keccakFTables,
      Build.X64.keccakPaddingTables, Build.X64.keccakWindowsTables, ProverAsm.Statement.Bus.layoutConsts,
      Build.X64.layoutOfTables, ProverAsm.Statement.Keccak.linearTables, oodTables,
      ProverAsm.Statement.Whir.X64.openTables, ProverAsm.Statement.Bus.productsIntoRodata,
      ProverAsm.Statement.Bus.productsRodata, ProverAsm.Statement.KeccakGkr.proveLayerTables,
      ProverAsm.Statement.Whir.X64.recTables, runLayersTables, Build.X64.runRodata,
      ProverAsm.Statement.Bus.scaledTables, ProverAsm.Statement.Bus.squareRodata, standardTables,
      ProverAsm.Statement.Bus.stateDerivedRodata, Build.X64.tableFillTables, ProverAsm.Statement.Bus.tableRodata,
      ProverAsm.Statement.Bus.tablesRodata, transformTables, twiddleTables, Build.X64.unwrittenCellTables,
      Build.X64.weightsOfTables, proverConstants, proverRelroTargets][i]? = some L)
    (ht : t ∈ L) : t ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨L, List.mem_of_getElem? hL, ht⟩

private theorem layoutOf_mem {t : Label × List UInt8} (ht : t ∈ layoutOfRodata) : t ∈ proverRodata := by
  unfold layoutOfRodata at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · exact mem_rodata (i := 15) rfl ht
  · exact mem_rodata (i := 4) rfl ht
  · exact mem_rodata (i := 26) rfl ht
  · exact mem_rodata (i := 31) rfl ht
  · exact mem_rodata (i := 28) rfl ht
  · exact mem_rodata (i := 8) rfl ht
  · exact mem_rodata (i := 7) rfl ht
  · exact mem_rodata (i := 11) rfl ht

/-- `tables()`' two constants and their bytes. -/
private abbrev twoConsts : List (Label × LeanVM.Parameters.E) :=
  [(oneLabel, ProverAsm.Model.Layout.Verifier.eNew 1 0 0), (genLabel, ProverAsm.Model.Layout.Verifier.eGen)]

private theorem consts_ok : ∀ c ∈ twoConsts, (c.1, [c.2].flatMap LeanVM.Parameters.E.toBytes) ∈
      ProverAsm.Statement.Bus.layoutConsts ∧ ([c.2].flatMap LeanVM.Parameters.E.toBytes).length = 24 := by
  decide +kernel

private theorem pools_ok : ∀ p ∈ poolWords, (p.1, wordsLE p.2) ∈ ProverAsm.Statement.Bus.balanceRodata ∧
    (wordsLE p.2).length = 8 * p.2.length ∧ (∀ v ∈ p.2, v < 2 ^ 64) ∧ ∀ i < p.2.length, ∀ j < 8,
      (wordsLE p.2).getD (8 * i + j) 0 = (LeanVM.Protocol.KeccakHash.wordBytes (p.2.getD i 0).toUInt64).getD j 0 := by
  decide +kernel

private theorem pool_syms : ∀ l ∈ stackOffsetsGot, l ∈ runtimeSyms := by decide

/-! ## In place -/

variable [Kraken.Labels] {E : PoolEnv} {S : Nat} {m : MachineData} {σ : RtState}

/-- **A region of the read-only data in place**: mapped, off the stack, the GOT slots and the runtime's memory. -/
structure RoPlace (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  mapped : Mapped m.dmem a n
  offStack : OffStack m S a n
  got : GotApart a n
  own : ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)

theorem ProveStatics.roPlace (h : ProveStatics E S m)
    (hno : ∀ r ∈ proveRo, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) {r : BitVec 64 × Nat} (hr : r ∈ proveRo) :
    RoPlace σ S m r.1 r.2 := by
  obtain ⟨hm, hnw, hg⟩ := h.place r hr
  exact ⟨hm, ⟨hnw, ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (Nat.succ_pos _)
    (proveRo_image r hr).1 fun i hi ↦ h.offStack r hr _ (ProverAsm.Runtime.inRange_add hi))⟩, hg, hno r hr⟩

private theorem ro_of_image {r : BitVec 64 × Nat} (h : r ∈ imageRo) : r ∈ proveRo := List.mem_append_right _ h

private theorem ro_table {t : Label × List UInt8} (h : t ∈ proverRodata) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ proveRo :=
  ro_of_image (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) h)))

private theorem ro_vtable {v : Label × Nat} (h : v ∈ Build.X64.tableVtableSizes) : (addrOf v.1, v.2) ∈ proveRo := by
  unfold proveRo
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) h)))))

/-- `value_column`'s jump table is in `proveRo`. -/
private theorem valueColumn_ro : ∀ t ∈ valueColumnRodata,
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ proveRo := by
  have hvc : (ProverAsm.Bus.X64.LayoutTables.valueColumnRodata).map (fun t ↦ ((Kraken.label! t.1).toBitVec,
      t.2.length)) = [(addrOf ProverAsm.Bus.X64.LayoutTables.valueColumnJtLabel,
        ((ProverAsm.Bus.X64.LayoutTables.valueColumnArms.map RelroItem.rel32).map RelroItem.size).sum)] := by
    rw [ProverX64V3Clmul.Execute.ExecOnce.rel32_size]
    simp [valueColumnRodata, addrOf]
  intro t ht
  have hx := List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) ht
  rw [hvc, List.mem_singleton] at hx
  rw [hx]
  exact ro_of_image (relro_imageRo (t := (ProverAsm.Bus.X64.LayoutTables.valueColumnJtLabel,
      ProverAsm.Bus.X64.LayoutTables.valueColumnArms.map RelroItem.rel32))
      (ProverX64V3Clmul.Execute.ExecOnce.mem_relro (i := 0) (j := 3) (L := proverRelro0) rfl rfl))

/-- **A slice table of the image** at a multiple of `8`. -/
private theorem refTable (h : ProveStatics E S m) (hno : ∀ r ∈ proveRo, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i))
    {t : Label × List (Label × Nat)} (ht : t ∈ sliceTables) : RefTableAt σ S t.1 t.2 m := by
  obtain ⟨is, hmem, hok⟩ := slices_ok t ht
  unfold refsOk at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨hsz, hall⟩ := hok
  have hp := h.roPlace hno (ro_of_image (relro_imageRo hmem))
  dsimp only at hp
  rw [hsz] at hp
  have hR := h.data.2 _ hmem
  have hl : t.1 ∈ sliceLabels := by
    rw [← sliceTables_labels]
    exact List.mem_map_of_mem ht
  refine ⟨⟨hp.mapped, hp.offStack⟩, h.more.slices _ hl, hp.own, fun i hi ↦ ?_⟩
  have hx := of_decide_eq_true (hall i (List.mem_range.mpr hi))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt (relro_sym hR h1 h2) (BitVec.isLt _), h5, relro_bytes hR h3 h4⟩

/-- **`stack_offsets`' constant pools.** -/
private theorem ProveStatics.stackPools (h : ProveStatics E S m)
    (hno : ∀ r ∈ proveRo, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) {areas : List (BitVec 64 × Nat)}
    (har : ∀ r ∈ proveRo, ∀ a ∈ areas, Apart r.1 r.2 a.1 a.2) : PoolsAt σ S areas m := by
  have hpool : ∀ p ∈ poolWords, ProverAsm.Statement.Whir.UsizesAt m.dmem (labelAddr p.1) p.2 ∧
      OffStack m S (labelAddr p.1) (8 * p.2.length) ∧
      (∀ a ∈ areas, Apart (labelAddr p.1) (8 * p.2.length) a.1 a.2) ∧
      (∀ l ∈ stackOffsetsGot, Apart (labelAddr p.1) (8 * p.2.length) (gotAddr l) 8) ∧
      ∀ i < 8 * p.2.length, ¬ σ.own (off (labelAddr p.1) i) := by
    intro p hp
    obtain ⟨hmem, hlen, hlt, hw⟩ := pools_ok p hp
    have hm := mem_rodata (i := 0) rfl hmem
    have hr := ro_table hm
    have hpl := h.roPlace hno hr
    dsimp only at hpl
    rw [hlen] at hpl
    have hb := (h.data.1 _ hm).1
    refine ⟨⟨hpl.offStack.1, fun i hi ↦ ⟨hlt _ (List.getElem_mem hi), fun j hj ↦ ?_⟩⟩, hpl.offStack, fun r hra ↦ ?_,
      fun l hl ↦ ?_, hpl.own⟩
    · have hj8 : j < 8 := by simpa [NativeRustc.length_wordBytes] using hj
      have hb2 := hb (8 * i + j) (by rw [hlen]; omega)
      have hx := hw i hi j hj8
      rw [ProverX64V3Clmul.Execute.ExecOnce.getD_of_lt' (by rw [hlen]; omega),
        ProverX64V3Clmul.Execute.ExecOnce.getD_of_lt' hi, ProverX64V3Clmul.Execute.ExecOnce.getD_of_lt' hj] at hx
      rw [off, NativeRustcX64.Sym.addr_add, ← hx]
      exact hb2
    · have hx := har _ hr r hra
      dsimp only at hx
      rwa [hlen] at hx
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange ?_ (by decide) fun i hi ↦ hpl.got l (pool_syms l hl) i hi
      have := (proveRo_image _ hr).1
      dsimp only at this
      rwa [hlen] at this
  have h0 : (labelAddr ".LCPI1167_0").toNat % 32 = 0 := by
    have hm := mem_rodata (i := 0) rfl (pools_ok (".LCPI1167_0", [0, 1, 2, 3]) (by decide)).1
    have hx := (h.data.1 _ hm).2
    have ha : tableAlign ".LCPI1167_0" = 32 := by decide +kernel
    dsimp only at hx
    rwa [ha] at hx
  exact ⟨hpool, pools_pairwise_apart (fun p hp ↦ (hpool p hp).1) h0 h.more.pools, h0⟩

/-- **What `layout_of` and its callees read of the image**, at a call of `prove_execution`. -/
theorem ProveStatics.layoutOfImage (h : ProveStatics E S m)
    (hno : ∀ r ∈ proveRo, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i))
    {areas : List (BitVec 64 × Nat)} (har : ∀ r ∈ proveRo, ∀ a ∈ areas, Apart r.1 r.2 a.1 a.2) :
    LayoutOfImage σ S areas m := by
  have htab : ∀ t ∈ proverRodata, TableAt m S t := fun t ht ↦ by
    have hp := h.roPlace hno (ro_table ht)
    exact ⟨h.data.1 t ht, hp.mapped, hp.offStack⟩
  have hslice := fun t ht ↦ refTable (t := t) h hno ht
  have hvr := valueColumn_ro
  obtain ⟨hvb, hve⟩ := h.valueColumn
  refine ⟨fun t ht ↦ htab t (layoutOf_mem ht), fun t ht ↦ (h.roPlace hno (ro_table (layoutOf_mem ht))).own,
    fun c hc ↦ ?_, hslice (keccakHeadLabel, strRefs keccakHeadNames) (by simp [sliceTables]),
    hslice (jumpColumnsLabel, strRefs jumpColumnNames) (by simp [sliceTables]), fun v hv ↦ ?_, fun v hv ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ (h.roPlace hno (hvr t ht)).own, hve,
    hslice (derefColumnsLabel, strRefs derefColumnNames) (by simp [sliceTables]),
    hslice (setColumnsLabel, strRefs setColumnNames) (by simp [sliceTables]),
    hslice (arithColumnsLabel, strRefs arithColumnNames) (by simp [sliceTables]),
    hslice (towerLanesLabel, towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) (by simp [sliceTables]),
    h.more.headEnd, h.stackPools hno har⟩
  · -- the constants `1` and `g`
    obtain ⟨hmem', hlen⟩ := consts_ok c hc
    have hmem := mem_rodata (i := 14) rfl hmem'
    have hr := ro_table hmem
    have hp := h.roPlace hno hr
    dsimp only at hp
    rw [hlen] at hp
    refine ⟨⟨hp.offStack.1, (h.data.1 _ hmem).1⟩, hp.offStack, fun r hra ↦ ?_, hp.own⟩
    have hx := har _ hr r hra
    dsimp only at hx
    rwa [hlen] at hx
  · -- the vtables' `count_columns` slots
    obtain ⟨is, hi, hok⟩ := vtables_ok v hv
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hok
    obtain ⟨h1, h2⟩ := of_decide_eq_true hk
    refine ⟨relro_sym (h.data.2 _ hi) h1 h2, ?_⟩
    have hn := (h.place _ (ro_vtable (ProverAsm.Bus.X64.LayoutOf.vt_mem v hv))).2.1
    unfold NoWrap at hn ⊢
    exact Nat.le_trans (Nat.add_le_add_left (show Build.X64.tableCountColumns + 8 ≤ 56 by decide) _) hn
  · have hp := h.roPlace hno (ro_vtable hv)
    exact ⟨hp.mapped, hp.offStack, hp.own⟩
  · -- `value_column`'s jump table
    have hp := h.roPlace hno (hvr t ht)
    refine ⟨⟨hvb t ht, ?_⟩, hp.mapped, hp.offStack⟩
    rw [valueColumnRodata, List.mem_singleton] at ht
    subst ht
    exact Nat.mod_one _

/-- **What `layout_of` reads of the image is in `proveRo`.** -/
theorem layoutOfImageRegions_ro : ∀ r ∈ layoutOfImageRegions, r ∈ proveRo := by
  have hs : ∀ t ∈ sliceTables, (addrOf t.1, 16 * t.2.length) ∈ proveRo := fun t ht ↦ by
    obtain ⟨is, hi, hok⟩ := slices_ok t ht
    unfold refsOk at hok
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hx := ro_of_image (relro_imageRo hi)
    dsimp only at hx
    rwa [hok.1] at hx
  have hc : ∀ c ∈ twoConsts, (addrOf c.1, 24) ∈ proveRo := fun c hc ↦ by
    obtain ⟨hmem, hlen⟩ := consts_ok c hc
    have hx := ro_table (mem_rodata (i := 14) rfl hmem)
    dsimp only at hx
    rwa [hlen] at hx
  intro r hr
  unfold layoutOfImageRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact ro_table (layoutOf_mem ht)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        exact ro_vtable hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hc _ List.mem_cons_self
      · exact hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · simpa [strRefs] using hs (keccakHeadLabel, strRefs keccakHeadNames) (by simp [sliceTables])
      · simpa [strRefs] using hs (jumpColumnsLabel, strRefs jumpColumnNames) (by simp [sliceTables])
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact valueColumn_ro t ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · simpa [strRefs] using hs (derefColumnsLabel, strRefs derefColumnNames) (by simp [sliceTables])
        · simpa [strRefs] using hs (setColumnsLabel, strRefs setColumnNames) (by simp [sliceTables])
        · simpa [strRefs] using hs (arithColumnsLabel, strRefs arithColumnNames) (by simp [sliceTables])
        · simpa using hs (towerLanesLabel, towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) (by simp [sliceTables])
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hmem, hlen, -⟩ := pools_ok p hp
      have hx := ro_table (mem_rodata (i := 0) rfl hmem)
      dsimp only at hx
      rwa [hlen] at hx

#guard_axioms ProveStatics.layoutOfImage
#guard_axioms layoutOfImageRegions_ro

end

end ProverAsm.Contract.Prove
