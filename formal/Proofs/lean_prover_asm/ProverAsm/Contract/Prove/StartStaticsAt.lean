module

public import ProverAsm.Contract.Prove.HoldStart
public import ProverAsm.Contract.Prove.ImageHere
public import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ColdStatics
public meta import ProverAsm.Contract.Prove.ImageLists
public meta import ProverAsm.Contract.Prove.ImageListsAll

/-!
# The static data at `start`'s call in `leanvm_prover_prove`

`startPreK_entry`: `start`'s precondition with the statics it writes (`StartPreK`), at the call `m`, from the walk's own `StartPre` there and the image at Prove's entry
(`CallImage`). The walk changes memory only in the entry's own stack, and no byte of the image is there, so the image is as at the entry (`imageHere_start`).

- `startStatics_here`: the read-only data (`StartK.StartStatics`), the regions of the image and `TABLES`' buffers.
- `keysPre_here`, `tailPre_here`, `staticsPre_here`: what `RandomState::new` and `Program::new` ask of the statics that they write.

**Open**, premises on Prove's entry that the image does not give: the statics of `hashmap_random_keys` hold valid values (`RandomStatics`, a clause of `ReadyState`); the
stack is off the live blocks (`StackOffLive`); no byte of `TABLES`' buffers is in the output's struct (`tables_off_out` gives it from a held set); the hole is unmapped;
and std's path error is not at the address `0`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.Shim.StartK (startWrites keysRegions keysCell KeysPre TailPre StaticsPre StartPreK)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion compiledDropJt jumpTables)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowInitVtableLabel GPowTablesAt gPowBlocks)
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

/-! ## The objects are the image's -/

theorem start_sub_all : startImage.Sub proveImageAll :=
  (Image.sub_add_left startImage setupImage).trans ((Image.sub_add_left _ runImageAll).trans execute_sub_proveAll)

theorem setup_sub_all : setupImage.Sub proveImageAll := setup_sub_prove.trans prove_sub_all

private theorem jumps_in : ∀ t ∈ [(hintsJtLabel, hintsJtTargets), (".LJTI18_0", decodeHintJt), (".LJTI18_1", decodeHintErrJt), (".LJTI12_0", rhintDropJt),
    compiledDropJt] ++ jumpTables, t ∈ proveImageAll.jumps := by heavy_decide

private theorem opJump_in : (DecodeOp.tableLabel, [".LLeanvmProverPinDecodeOp_8", ".LLeanvmProverPinDecodeOp_10", ".LLeanvmProverPinDecodeOp_18",
    ".LLeanvmProverPinDecodeOp_20", ".LLeanvmProverPinDecodeOp_15", ".LLeanvmProverPinDecodeOp_2"]) ∈ proveImageAll.jumps := by heavy_decide

private theorem empty_in : (emptyTableLabel, 32) ∈ setupImage.reads := by heavy_decide

private theorem keysIndex_in : keysTlsIndexLabel ∈ setupImage.tls := by heavy_decide

private theorem vtable_in : (gPowInitVtableLabel, 32, ProverAsm.Statement.Build.X64.gPowInitLabel) ∈ startImage.slots := by heavy_decide

private theorem utf8_length : utf8WidthBytes.length = 256 := by heavy_decide

private theorem tables_in : Obj.In proveImageAll (.static (gPowTablesLabel, 56)) := by heavy_decide

private theorem keys_in : ∀ o ∈ Obj.cell (keysDtpoffLabel, 24) :: hrkObjs, o.In proveImageAll ∧ o ≠ .static (gPowTablesLabel, 56) := by heavy_decide

private theorem keys_hrk : ∀ o ∈ hrkObjs, Obj.cell (keysDtpoffLabel, 24) ≠ o := by heavy_decide

section
variable [Host] {tb : BitVec 64}

/-- **What `start` only reads is fixed by the image.** -/
theorem startRo_fixed : ∀ r ∈ StartK.startRo, r ∈ proveImageAll.fixed := by
  have j := fun t ht ↦ jump_fixed (jumps_in t ht)
  have t : ∀ t ∈ startImage.tables, ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ proveImageAll.fixed := fun _ ht ↦ table_fixed (start_sub_all.tables ht)
  unfold StartK.startRo
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact j (hintsJtLabel, hintsJtTargets) (by simp)
    · exact j (".LJTI18_0", decodeHintJt) (by simp)
    · exact j (".LJTI18_1", decodeHintErrJt) (by simp)
    · exact j (".LJTI12_0", rhintDropJt) (by simp)
    · exact j compiledDropJt (by simp)
    · exact jump_fixed opJump_in
    · have h := t (utf8WidthLabel, utf8WidthBytes) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
      dsimp only at h
      rwa [utf8_length] at h
    · exact reads_fixed (setup_sub_all.reads empty_in)
    · exact t (emptyGroupLabel, List.replicate 16 0xFF)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact j p (List.mem_append_right _ hp)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact t p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))

/-- The tables of `clmul` and `keccak_f` are too. -/
theorem startTables_fixed : ∀ r ∈ tableRegions Bus.clmulRodata ++ tableRegions Keccak.keccakFTables, r ∈ proveImageAll.fixed := by
  refine List.forall_mem_append.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  · exact table_fixed (start_sub_all.tables (List.mem_append_left _ (List.mem_append_right _ hp)))
  · exact table_fixed (start_sub_all.tables (List.mem_append_right _ hp))

/-- **A region that `start` reads** is fixed by the image, or `TABLES`. -/
theorem staticRegions_image {r : BitVec 64 × Nat} (hr : r ∈ StartK.staticRegions) : r ∈ proveImageAll.fixed ∨ r = tablesRegion := by
  unfold StartK.staticRegions at hr
  rw [List.append_assoc] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inl (startRo_fixed r hr)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inl (slot_fixed (I := proveImageAll) (start_sub_all.slots vtable_in) :)
      · exact .inl (tls_fixed (I := proveImageAll) (setup_sub_all.tls keysIndex_in) :)
  · exact .inl (startTables_fixed r hr)

theorem startWrites_region {r : BitVec 64 × Nat} (hr : r ∈ startWrites tb) : r ∈ imageRegions proveImageAll tb :=
  (List.mem_append.mp (startWrites_image r hr)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)

/-- **What the image fixes is off what `start` writes.** -/
theorem startWrites_fixed (hl : ImageLink proveImageAll tb) {r w : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hw : w ∈ startWrites tb) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ InRange w.1 w.2 q :=
  (List.mem_append.mp (startWrites_image w hw)).elim (fun h ↦ hl.link.off r hr w h q hq) fun h ↦ hl.cellsOff r (List.mem_append_left _ hr) w h q hq

private theorem keys_obj {r : BitVec 64 × Nat} (hr : r ∈ keysRegions tb) : ∃ o ∈ Obj.cell (keysDtpoffLabel, 24) :: hrkObjs, o.at tb = r :=
  List.mem_map.mp (show r ∈ (Obj.cell (keysDtpoffLabel, 24) :: hrkObjs).map (·.at tb) from hr)

/-- The buffers of a built `TABLES` are live. -/
private theorem tables_live {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d) {b : BitVec 64 × Nat} (hb : b ∈ gPowBlocks d) : b ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := h
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  · rcases hst with h3 | ⟨-, hv⟩
    · rw [h3.2] at h0
      cases h0
    rw [gPowBlocks_built h0] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨bf, cp, hc, hq, -, -, hl, -⟩ := hv k (List.mem_range.mp hk)
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hq).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hl
  · rw [gPowBlocks_none h0] at hb
    cases hb

end

/-! ## The contents in memory that agrees on the regions -/

section
variable [Host] {σ : RtState} {d d' : DataMem}

omit [Host] in
private theorem bytes_same {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (e : ∀ q, InRange a bs.length q → d'.get? q = d.get? q) : BytesAt d' a bs :=
  fun i hi ↦ (e _ (ProverAsm.Runtime.inRange_add hi)).trans (h i hi)

private theorem opTable_same {k : Nat} (h : DecodeOp.TableAt d k) (e : ∀ q, InRange DecodeOp.tab 24 q → d'.get? q = d.get? q) : DecodeOp.TableAt d' k := by
  obtain ⟨hm, hn, hj⟩ := h
  refine ⟨fun i hi ↦ by rw [e _ (ProverAsm.Runtime.inRange_add hi)]; exact hm i hi, hn, fun j hj' ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := hj j hj'
  refine ⟨v, fun i hi ↦ (e _ ?_).trans (hb i hi), hv⟩
  have hi' : i < 4 := by simpa only [List.length_map, List.length_range] using hi
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

omit [Host] in
/-- The first nine regions of `startRo`. -/
private theorem ro_mem [Host] :
    ((Kraken.label! hintsJtLabel).toBitVec, 64) ∈ StartK.startRo ∧
    ((Kraken.label! ".LJTI18_0").toBitVec, 64) ∈ StartK.startRo ∧
    ((Kraken.label! ".LJTI18_1").toBitVec, 64) ∈ StartK.startRo ∧
    ((Kraken.label! ".LJTI12_0").toBitVec, 64) ∈ StartK.startRo ∧
    ((Kraken.label! compiledDropJt.1).toBitVec, 4 * compiledDropJt.2.length) ∈ StartK.startRo ∧
    ((Kraken.label! DecodeOp.tableLabel).toBitVec, 24) ∈ StartK.startRo ∧
    ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ StartK.startRo ∧
    ((Kraken.label! emptyTableLabel).toBitVec, 32) ∈ StartK.startRo ∧
    ((Kraken.label! emptyGroupLabel).toBitVec, 16) ∈ StartK.startRo :=
  ⟨List.mem_append_left _ (List.mem_append_left _ (.head _)),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _)))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
    List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))⟩

/-- The jump tables of `StaticsContent`, in memory that agrees on `startRo`. -/
private theorem jumps_same (ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) (h5 : RelJtAt d ".LJTI18_0" decodeHintJt)
    (h6 : RelJtAt d ".LJTI18_1" decodeHintErrJt) (h7 : RelJtAt d ".LJTI12_0" rhintDropJt) (h8 : RelJtAt d compiledDropJt.1 compiledDropJt.2) :
    RelJtAt d' ".LJTI18_0" decodeHintJt ∧ RelJtAt d' ".LJTI18_1" decodeHintErrJt ∧ RelJtAt d' ".LJTI12_0" rhintDropJt ∧ RelJtAt d' compiledDropJt.1 compiledDropJt.2 :=
  let ⟨_, m1, m2, m3, m4, _⟩ := ro_mem
  ⟨RelJtAt.of_same h5 (ro _ m1), RelJtAt.of_same h6 (ro _ m2), RelJtAt.of_same h7 (ro _ m3), RelJtAt.of_same h8 (ro _ m4)⟩

/-- `Program::new`'s jump tables. -/
private theorem newJumps_same (ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) (h : ∀ t ∈ jumpTables, RelJtAt d t.1 t.2) :
    ∀ t ∈ jumpTables, RelJtAt d' t.1 t.2 := fun t ht ↦
  have hm : ((addrOf t.1, 4 * t.2.length) : BitVec 64 × Nat) ∈ StartK.startRo :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List Label ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) ht))
  RelJtAt.of_same (h t ht) (ro _ hm)

omit [Host] in
private theorem bytes_sized {a : BitVec 64} {bs : List UInt8} {n : Nat} (hn : bs.length = n) (h : BytesAt d a bs) (e : ∀ q, InRange a n q → d'.get? q = d.get? q) :
    BytesAt d' a bs := by
  subst hn
  exact bytes_same h e

/-- The width table. -/
private theorem utf8_same (ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) (h : TableDataAt d (utf8WidthLabel, utf8WidthBytes)) :
    TableDataAt d' (utf8WidthLabel, utf8WidthBytes) := by
  obtain ⟨-, -, -, -, -, -, m6, -⟩ := ro_mem
  exact ⟨bytes_sized utf8_length h.1 (ro _ m6), h.2⟩

/-- The pools. -/
private theorem pools_same (ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q)
    (h : HashTable.PoolsAt d (rehashPools ++ insertPools ++ decodeHintPools)) : HashTable.PoolsAt d' (rehashPools ++ insertPools ++ decodeHintPools) := fun p hp ↦
  have hm : (((Kraken.label! p.1).toBitVec, p.2.length) : BitVec 64 × Nat) ∈ HashTable.poolRegions (rehashPools ++ insertPools ++ decodeHintPools) :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  ⟨bytes_same (h p hp).1 (ro _ (List.mem_append_right _ hm)), (h p hp).2⟩

/-- The empty table and its group. -/
private theorem empty_same (ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) (h : EmptyTableAt d) : EmptyTableAt d' := by
  obtain ⟨-, -, -, -, -, -, -, m7, m8⟩ := ro_mem
  obtain ⟨e1, e2, e3, e4⟩ := h
  have he := ro _ m7
  refine ⟨e1.of_agree fun i hi ↦ he _ (ProverAsm.Runtime.inRange_add (by omega)), fun i hi ↦ (he _ ?_).trans (e2 i hi),
    bytes_sized List.length_replicate e3 (ro _ m8), e4⟩
  have hi' : i < 24 := by simpa only [List.length_replicate] using hi
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

/-- The tables of `clmul` and `keccak_f`. -/
private theorem tables_same (s : ∀ r ∈ StartK.staticRegions, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q)
    (h : ∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], ∀ t ∈ ts, TableDataAt d t) : ∀ ts ∈ [Bus.clmulRodata, Keccak.keccakFTables], ∀ t ∈ ts, TableDataAt d' t := by
  have key : ∀ t : Label × List UInt8, TableDataAt d t → ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ StartK.staticRegions → TableDataAt d' t := fun t h hm ↦
    ⟨bytes_same h.1 (s _ hm), h.2⟩
  intro ts hts t ht
  refine key t (h ts hts t ht) ?_
  have hm : ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ tableRegions ts := List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) ht
  rcases List.mem_cons.mp hts with rfl | hts
  · exact List.mem_append_left _ (List.mem_append_right _ hm)
  · obtain rfl := List.mem_singleton.mp hts
    exact List.mem_append_right _ hm

/-- **What the data hold**, in memory that agrees with it on their regions. -/
theorem staticsContent_same (h : StartK.StaticsContent σ d) (e : AgreeOn d d' (StartK.staticsIn d)) : StartK.StaticsContent σ d' := by
  have a : ∀ r ∈ StartK.staticsIn d, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact e r hr i hi
  have s : ∀ r ∈ StartK.staticRegions, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr ↦ a r (List.mem_append_left _ hr)
  have ro : ∀ r ∈ StartK.startRo, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr ↦
    s r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have hv : ((addrOf gPowInitVtableLabel + 32#64, 8) : BitVec 64 × Nat) ∈ StartK.staticRegions :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _))))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨j5, j6, j7, j8⟩ := jumps_same ro h5 h6 h7 h8
  obtain ⟨m0, -, -, -, -, m5, -⟩ := ro_mem
  exact ⟨gPowTables_same h1 (fun i hi ↦ e _ (List.mem_append_left _ StartK.tablesRegion_mem) i hi) fun q ⟨b, hb, hq⟩ ↦ a b (List.mem_append_right _ hb) q hq,
    ⟨h2.1.of_agree fun i hi ↦ s _ hv _ (ProverAsm.Runtime.inRange_add hi), h2.2⟩, tables_same s h3,
    hintsJtAt_congr h4 fun i hi ↦ ro _ m0 _ (ProverAsm.Runtime.inRange_add hi), j5, j6, j7, j8, fun k hk ↦ opTable_same (h9 k hk) (ro _ m5), newJumps_same ro h10,
    utf8_same ro h11, pools_same ro h12, empty_same ro h13⟩

/-- **`StartK.StartStatics` in memory that agrees on its regions.** -/
theorem startStatics_same {stk : BitVec 64 × Nat} {objs : List (BitVec 64 × Nat)} (h : StartK.StartStatics σ d stk objs) (e : AgreeOn d d' (StartK.staticsIn d)) :
    StartK.StartStatics σ d' stk objs := by
  obtain ⟨-, hc, hr, hown⟩ := h
  have hgb : gPowBlocks d' = gPowBlocks d := StartK.gPowBlocks_congr fun i hi ↦ e _ (List.mem_append_left _ StartK.tablesRegion_mem) i hi
  unfold StartK.StartStatics StartK.staticsIn
  rw [hgb]
  exact ⟨hc d' e, fun d'' h'' ↦ hc d'' fun r hr' i hi ↦ (h'' r hr' i hi).trans (e r hr' i hi), hr,
    fun r hr' ↦ ⟨fun i hi ↦ by rw [e r hr' i hi]; exact (hown r hr').1 i hi, (hown r hr').2⟩⟩

end

/-! ## What the callees ask, from the image in memory -/

section
variable [Host] {S off : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData}

/-- **What `start` reads, at a call `m`**: `hc`, the contents; `hla`, `hg`: the live blocks; `hstk`, `hobj`: no byte of the image or of `TABLES`' buffers is on the stack
or in the objects `objs`. -/
theorem startStatics_here (h : ImageHere proveImageAll S σ tb off m) (hc : StartK.StaticsContent σ m.dmem) (hla : LiveApart σ m.dmem)
    (hg : ∀ b ∈ σ.live, GotApart b.1 b.2) (hstk : ∀ b ∈ gPowBlocks m.dmem, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) {objs : List (BitVec 64 × Nat)}
    (hobj : ∀ o ∈ objs, ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions proveImageAll tb) q ∧ ¬ InRegions (gPowBlocks m.dmem) q) :
    StartK.StartStatics σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m S) objs := by
  have hreg : ∀ r ∈ StartK.staticRegions, r ∈ imageRegions proveImageAll tb := fun r hr ↦ (staticRegions_image hr).elim fixed_region fun e ↦
    e ▸ Obj.region (o := .static (gPowTablesLabel, 56)) tables_in
  refine ⟨hc, fun d' e ↦ staticsContent_same hc e, fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;> rcases List.mem_append.mp hr with hr | hr
  · exact ⟨h.link.noWrap (hreg r hr), h.link.got (hreg r hr), fun i hi ↦ ⟨(h.byte (hreg r hr) (ProverAsm.Runtime.inRange_add hi)).2.2.2.1, fun o ho hx ↦
      (hobj o ho _ hx).1 ⟨r, hreg r hr, ProverAsm.Runtime.inRange_add hi⟩⟩⟩
  · have hl := tables_live hc.1 hr
    exact ⟨(hla.2.2 r hl).2.1, hg r hl, fun i hi ↦ ⟨hstk r hr _ (ProverAsm.Runtime.inRange_add hi), fun o ho hx ↦
      (hobj o ho _ hx).2 ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩⟩⟩
  · exact ⟨(h.image r (hreg r hr)).1, fun i hi ↦ (h.byte (hreg r hr) (ProverAsm.Runtime.inRange_add hi)).2.1⟩
  · have hl := tables_live hc.1 hr
    exact ⟨(hla.2.2 r hl).1, hla.1 r hl⟩

omit [Host] in
private theorem hrk_lists : (hrkDeviceVtable, 32, hrkDeviceClosure) ∈ setupImage.slots ∧ (hrkOsTable, 16, hrkIsInterrupted) ∈ setupImage.slots ∧
    (hrkOsTable, 24) ∈ setupImage.reads ∧ (".LCPI1124_0", 16) ∈ setupImage.reads ∧ (∀ l ∈ hrkLibcSyms, l ∈ setupImage.got) ∧ "open64" ∈ setupImage.got ∧
    "getrandom" ∈ setupImage.weak := by heavy_decide

omit [Host] in
private theorem hrk_jumps : (".LJTI1119_0", (List.range 38).map hrkJump) ∈ setupImage.jumps ∧ (".LJTI1119_1", (List.range 38).map hrkJumpSys) ∈ setupImage.jumps := by
  heavy_decide

omit [Host] in
private theorem hrk_setup : hrkObjs ⊆ setupObjs := by heavy_decide

/-- **`hashmap_random_keys`' part**, with a pool or with none (`randomInit_of` is for a process with none). -/
theorem randomInit_here {I : Image} (h : ImageHere I S σ tb off m) (hr : RandomStatics m.dmem) (ha : (rspOf m).toNat % 16 = 8) : RandomInit S σ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrk_lists
  have hI := h.sub
  have hw : ∀ r ∈ hrkWrites, ∃ o ∈ hrkObjs, o.at tb = r := fun r hr ↦ List.mem_map.mp (hrkWrites_eq (tb := tb) ▸ hr)
  have hreg : ∀ r ∈ hrkWrites, r ∈ imageRegions I tb := fun r hr ↦ by
    obtain ⟨o, ho, rfl⟩ := hw r hr
    exact Obj.region (setupObj_in hI (hrk_setup ho))
  refine ⟨hr, slot_at h.file hI h1, slot_at h.file hI h2, ⟨fun l hl ↦ h.loader.got l (hI.got (h5 l hl)), h.loader.weak _ (hI.weak h7)⟩,
    objs_pairwise h.link hI hrk_setup (by decide +kernel), fun w hw' r hr ↦ ?_, fun r hr ↦ ?_, ha, fun w hw' ↦ h.link.got (hreg w hw'), h.loader.got _ (hI.got h6),
    jumpTab_of h.file (hI.jumps hrk_jumps.1) (by simp) fun i hi ↦ by simp, jumpTab_of h.file (hI.jumps hrk_jumps.2) (by simp) fun i hi ↦ by simp,
    (h.image _ (fixed_region (reads_fixed (hI.reads h4)))).1, (h.image _ (fixed_region (reads_fixed (hI.reads h3)))).1, h.link.path⟩
  · obtain ⟨o, ho, rfl⟩ := hw w hw'
    have hf := hrkReads_fixed hI r hr
    refine Fragment.apart_of_disjoint ?_ (hrkReads_pos r hr) (h.link.noWrap (hreg _ hw')) (h.link.noWrap (fixed_region (tb := tb) hf)) fun q hq hq' ↦
      obj_fixed h.link (setupObj_in hI (hrk_setup ho)) hf hq' hq
    rw [Obj.size_at]
    exact setupObjs_pos o (hrk_setup ho)
  · have hr' : r ∈ imageRegions I tb := (List.mem_append.mp hr).elim (hreg r) fun hr ↦ fixed_region (hrkReads_fixed hI r hr)
    exact ⟨h.link.noWrap hr', fun i hi ↦ ⟨(h.byte hr' (ProverAsm.Runtime.inRange_add hi)).2.2.2.1, (h.byte hr' (ProverAsm.Runtime.inRange_add hi)).2.1⟩⟩

/-- **What `RandomState::new` needs**, for the exact set of the statics that `start` writes. -/
theorem keysPre_here (h : ImageHere proveImageAll S σ tb off m) {objs : List (BitVec 64 × Nat)}
    (hs : StartK.StartStatics σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m S) objs) (hr : RandomStatics m.dmem) (ha : (rspOf m).toNat % 16 = 8) :
    KeysPre (InRegions (startWrites tb)) tb σ m S := by
  have hk : ∀ r ∈ keysRegions tb, r ∈ startWrites tb := fun _ hr ↦ List.mem_cons_of_mem _ hr
  have hkr : ∀ r ∈ keysRegions tb, r ∈ imageRegions proveImageAll tb := fun r hr ↦ startWrites_region (hk r hr)
  have hc : (keysCell tb, 24) ∈ keysRegions tb := List.mem_cons_self
  have hidx : (addrOf keysTlsIndexLabel, 16) ∈ proveImageAll.fixed := tls_fixed (setup_sub_all.tls keysIndex_in)
  have hoff : ∀ p, InRegions (keysRegions tb) p → ¬ InRegions (StartK.staticsIn m.dmem) p := fun p ⟨w, hw, hp⟩ ⟨r, hr, hq⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · rcases staticRegions_image hr with hr | rfl
      · exact startWrites_fixed h.link hr (hk w hw) hq hp
      · obtain ⟨o, ho, rfl⟩ := keys_obj hw
        exact obj_disjoint h.link (keys_in o ho).1 tables_in (keys_in o ho).2 hp hq
    · exact (h.byte (hkr w hw) hp).2.2.2.2 r (tables_live hs.1.1 hr) hq
  refine ⟨⟨(h.image _ (fixed_region hidx)).1, h.loader.tls _ (setup_sub_all.tls keysIndex_in), (h.image _ (hkr _ hc)).1, h.link.noWrap (hkr _ hc)⟩,
    h.link.noWrap (fixed_region (tb := tb) hidx), fun i hi ↦ (h.byte (fixed_region hidx) (ProverAsm.Runtime.inRange_add hi)).2.2.2.1, fun r hr ↦ ?_,
    fun σs stk objs' hs' d' hd ↦ startStatics_same hs' fun r hr i hi ↦ hd _ ?_, hoff, randomInit_here h hr ha, ?_⟩
  · refine ⟨(h.image r (hkr r hr)).1, h.link.noWrap (hkr r hr), h.link.got (hkr r hr), fun i hi ↦ ?_⟩
    have hb := h.byte (hkr r hr) (ProverAsm.Runtime.inRange_add hi)
    exact ⟨⟨r, hk r hr, ProverAsm.Runtime.inRange_add hi⟩, hb.2.2.2.1, hb.2.1⟩
  · have hx := ProverAsm.Runtime.inRange_add (a := r.1) hi
    obtain ⟨h1, h2⟩ := hs.2.2.2 r hr
    rintro (hp | hp | hp | hp)
    · exact hoff _ hp ⟨r, hr, hx⟩
    · exact h2 i hi hp
    · exact ((hs.2.2.1 r hr).2.2 i hi).1 (Nat.lt_of_lt_of_le hp (Nat.le_add_right S 8))
    · exact not_none_of_some (h1 i hi) hp
  · rintro p hp ⟨r, hr, hq⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (hrkWrites_eq (tb := tb) ▸ hr)
      exact obj_disjoint h.link (keys_in _ List.mem_cons_self).1 (keys_in o (List.mem_cons_of_mem _ ho)).1 (keys_hrk o ho) hp hq
    · exact startWrites_fixed h.link (hrkReads_fixed setup_sub_all r hr) (hk _ hc) hq hp

omit [Host] in
/-- The tables that `Program::new`'s callees read are fixed by the image. -/
private theorem tail_fixed [Host] : ∀ r ∈ tableRegions Bus.clmulRodata ++ tableRegions Keccak.keccakFTables ++
    (jumpTables ++ [compiledDropJt]).map (fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)), r ∈ proveImageAll.fixed := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · exact startTables_fixed r hr
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj' : j ∈ proveImageAll.jumps := (List.mem_append.mp hj).elim (fun hj ↦ jumps_in j (List.mem_append_right _ hj)) fun hj ↦
      jumps_in j (List.mem_append_left _ (by rw [List.mem_singleton.mp hj]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    exact jump_fixed hj'

/-- `TABLES` is apart from what the image fixes and from each live block. -/
private theorem tables_apart (h : ImageHere proveImageAll S σ tb off m) :
    (∀ r ∈ proveImageAll.fixed, 0 < r.2 → Apart r.1 r.2 tablesRegion.1 56 ∧ Apart tablesRegion.1 56 r.1 r.2) ∧
      (LiveApart σ m.dmem → ∀ b ∈ σ.live, Apart b.1 b.2 tablesRegion.1 56) := by
  have ht : tablesRegion ∈ startWrites tb := List.mem_cons_self
  have hn : NoWrap tablesRegion.1 56 := h.link.noWrap (startWrites_region ht)
  refine ⟨fun r hr h0 ↦ ?_, fun hla b hb ↦ ?_⟩
  · have hw := h.link.noWrap (fixed_region (tb := tb) hr)
    have hd : ∀ q, InRange r.1 r.2 q → ¬ InRange tablesRegion.1 56 q := fun q hq ↦ startWrites_fixed h.link hr ht hq
    exact ⟨Fragment.apart_of_disjoint h0 (Nat.succ_pos 55) hw hn hd, Fragment.apart_of_disjoint (Nat.succ_pos 55) h0 hn hw fun q hq hx ↦ hd q hx hq⟩
  · have hm := hla.2.2 b hb
    exact Fragment.apart_of_disjoint hm.2.2.2.2.1 (Nat.succ_pos 55) hm.2.1 hn fun q hq hx ↦ (h.byte (startWrites_region ht) hx).2.2.2.2 b hb hq

/-- The GOT slot of `__errno_location`. -/
private theorem errno_here (h : ImageHere proveImageAll S σ tb off m) :
    OnceErrnoSlot S m ∧ ∀ i < 8, ¬ σ.own (gotAddr "__errno_location" + BitVec.ofNat 64 i) := by
  have hg : (gotAddr "__errno_location", 8) ∈ imageRegions proveImageAll tb := fixed_region (got_fixed (setup_sub_all.got errno_got))
  exact ⟨⟨(h.image _ hg).1, h.link.noWrap hg, fun i hi ↦ (h.byte hg (ProverAsm.Runtime.inRange_add hi)).2.2.2.1⟩, fun i hi ↦
    (h.byte hg (ProverAsm.Runtime.inRange_add hi)).2.1⟩

/-- **What phase H's `Program::new` needs**, for the same set. -/
theorem tailPre_here (h : ImageHere proveImageAll S σ tb off m) (hla : LiveApart σ m.dmem) (hstk : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (ha : (rspOf m).toNat % 16 = 8) : TailPre (InRegions (startWrites tb)) σ m S := by
  have ht : tablesRegion ∈ startWrites tb := List.mem_cons_self
  obtain ⟨hf, hl⟩ := tables_apart h
  obtain ⟨he, ho⟩ := errno_here h
  have h1 := (hf _ (slot_fixed (start_sub_all.slots vtable_in)) (Nat.succ_pos 7)).1
  have h2 := (hf _ (got_fixed (setup_sub_all.got errno_got)) (Nat.succ_pos 7)).2
  have h3 : ProverAsm.Statement.Commit.X64.RegionsApart [tablesRegion] (tableRegions Bus.clmulRodata ++ tableRegions Keccak.keccakFTables ++
      (jumpTables ++ [compiledDropJt]).map fun t ↦ ((Kraken.label! t.1).toBitVec, 4 * t.2.length)) := by
    rintro p ⟨t, ht', hp⟩ ⟨r, hr, hq⟩
    rw [List.mem_singleton.mp ht'] at hp
    exact startWrites_fixed h.link (tail_fixed r hr) ht hq hp
  exact ⟨ha, hstk, hl hla, h3, h1, fun i hi ↦ ⟨tablesRegion, ht, ProverAsm.Runtime.inRange_add hi⟩, he, ho, h2⟩

end

/-! ## At `start`'s call -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {m : MachineData}

/-- A held set that has `TABLES`' buffers keeps them off the output's struct. -/
theorem tables_off_out {H : HoldSet} (K : HoldEntry b H R) (hF : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → H.F q) :
    ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q := fun q hq ↦
  K.objs.range (b := (b.outp, 32)) (by simp [ProverX64V3Clmul.Shim.Ctx.callObjs]) q (hF q hq)

omit [Host] in
private theorem stack_call {q : BitVec 64} (hq : InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q) : scratchRet b.m0 (frameSize + b.S) q := by
  unfold scratchRet
  rw [BitVec.ofNat_add, ← BitVec.sub_sub, show frameSize + b.S + 8 = b.S + frameSize + 8 by omega]
  exact hq

private theorem image_off (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) {q : BitVec 64}
    (hq : InRegions (imageRegions proveImageAll tb) q) : OffRun b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0 q :=
  let ⟨r, hr, hx⟩ := hq
  (List.mem_append.mp hr).elim (fun hr ↦ (himg.held.held r hr).2 q hx) fun hr ↦ (himg.held.cells r hr).2 q hx

/-- **The image at `start`'s call**, as at Prove's entry: the walk changes only the entry's own stack. -/
theorem imageHere_start (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hpath : addrOf hrkPathError ≠ 0)
    (hh : HoleUnmapped b.m0.dmem) (he : EntryBase b x R) (hsp : rspOf m = b.base)
    (hs : ∀ q, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → m.dmem.get? q = b.m0.dmem.get? q) :
    ImageHere proveImageAll b.S b.σ₀ tb off m := by
  have same : ∀ r ∈ imageRegions proveImageAll tb, ∀ q, InRange r.1 r.2 q → m.dmem.get? q = b.m0.dmem.get? q := fun r hr q hq ↦
    hs q fun hx ↦ (image_off himg ⟨r, hr, hq⟩).2.2 (.inr (.inr (.inr (stack_call hx))))
  have hmap : ∀ r ∈ imageRegions proveImageAll tb, Mapped b.m0.dmem r.1 r.2 := fun r hr ↦
    (List.mem_append.mp hr).elim (fun hr ↦ (himg.held.held r hr).1) fun hr ↦ (himg.held.cells r hr).1
  refine ⟨setup_sub_all, himg.imageLink hpath, himg.file.of_same fun r hr ↦ same r (fixed_region hr), himg.loader.of_same fun r hr ↦ same r (fixed_region hr),
    fun r hr ↦ ⟨fun i hi ↦ ?_, fun q hq ↦ ?_⟩, fun q hq ↦ ?_, fun q hq hx ↦ ?_⟩
  · rw [same r hr _ (ProverAsm.Runtime.inRange_add hi)]
    exact hmap r hr i hi
  · exact ⟨(image_off himg ⟨r, hr, hq⟩).1, (image_off himg ⟨r, hr, hq⟩).2.1⟩
  · by_cases hx : InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q
    · exact absurd (hh q hq) (not_none_of_some (BarFix.mapped he.stack.2.2 (stack_call hx)))
    · rw [hs q hx]
      exact hh q hq
  · refine (image_off himg hx).2.2 (.inr (.inr (.inr (stack_call ?_))))
    unfold scratchRet at hq
    rw [hsp] at hq
    exact Nat.lt_of_lt_of_le hq (by omega)

/-- **`start`'s precondition with the statics it writes, at its call `m` in `leanvm_prover_prove`.** `himg` to `he`: the image and the facts at Prove's entry. `hrnd`,
`hlive`, `hout`: the premises that the image does not give. `hsp` to `hs`: the state `m`. `hpre`: `start`'s own precondition there, with no statics. -/
theorem startPreK_entry (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hpath : addrOf hrkPathError ≠ 0)
    (hh : HoleUnmapped b.m0.dmem) (he : EntryBase b x R) (hrnd : RandomStatics b.m0.dmem)
    (hlive : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q)
    (hsp : rspOf m = b.base) (hdi : reg m .rdi = b.res) (hdx : reg m .rdx = b.outp)
    (hs : ∀ q, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → m.dmem.get? q = b.m0.dmem.get? q)
    (hpre : StartPre b.rt b.S (fun _ ↦ False) b.σ₀ x R b.buf b.cap m) : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m := by
  have hfs : frameSize = 912 := rfl
  have h3 := he.rsp
  have h4 := stack_toNat he
  have h5 := ProverX64V3Clmul.Shim.Ctx.base_toNat he
  have h := imageHere_start himg hpath hh he hsp hs
  have hres : ∀ q, InRange b.res 296 q → InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q := fun q hq ↦
    stack_of_frame he (o := 48) (n := 296) (by omega) hq
  have hrun : ∀ q, InRegions (imageRegions proveImageAll tb) q → ¬ InRange b.res 296 q ∧ ¬ InRange b.outp 32 q ∧ ¬ R q := fun q hq ↦
    have ho := (image_off himg hq).2.2
    ⟨fun hx ↦ ho (.inr (.inr (.inr (stack_call (hres q hx))))), fun hx ↦ ho (.inr (.inl hx)), fun hx ↦ ho (.inl hx)⟩
  have ha : (rspOf m).toNat % 16 = 8 := by
    have := he.align
    rw [hsp]
    omega
  have hgb : gPowBlocks m.dmem = gPowBlocks b.m0.dmem := StartK.gPowBlocks_congr fun i hi ↦ hs _ fun hx ↦
    (image_off himg ⟨_, Obj.region (o := .static (gPowTablesLabel, 56)) tables_in, ProverAsm.Runtime.inRange_add hi⟩).2.2 (.inr (.inr (.inr (stack_call hx))))
  obtain ⟨hrt, hdf, hin, houtp, hco, h6, h7, h8, h9, hst, -⟩ := id hpre
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩, -⟩ := id hst
  have hla := hrt.2.2.1
  have hnl : ∀ l ∈ b.σ₀.live, ∀ q, InRange l.1 l.2 q → ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q := fun l hl q hq hx ↦
    Fragment.not_apart (hla.2.2 l hl).2.1 (by unfold NoWrap; omega) hq hx (hlive l hl)
  have hsm : ∀ q, InRegions (startWrites tb) q → InRegions (imageRegions proveImageAll tb) q := fun q ⟨r, hr, hq⟩ ↦ ⟨r, startWrites_region hr, hq⟩
  have hstat : StartK.StartStatics b.σ₀ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m b.S) [(reg m .rdi, 296), (reg m .rdx, 32)] := by
    refine startStatics_here h ⟨c1, c2, c3, c4, c5, c6, c7, h.file.relJt h.link.link (jumps_in _ (by simp)), c8, c9, c10, c11, c12⟩ hla hrt.2.2.2.2.1.2.1
      (fun l hl q hq hx ↦ hnl l (tables_live c1 hl) q hq ?_) fun o ho q hq ↦ ?_
    · unfold scratchRet at hx
      rw [hsp] at hx
      exact Nat.lt_of_lt_of_le hx (by omega)
    · rw [hdi, hdx] at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact ⟨fun hx ↦ (hrun q hx).1 hq, fun ⟨l, hl, hx⟩ ↦ hnl l (tables_live c1 hl) q hx (hres q hq)⟩
      · exact ⟨fun hx ↦ (hrun q hx).2.1 hq, fun hx ↦ hout q (hgb ▸ hx) hq⟩
  have hrnd' : RandomStatics m.dmem := by
    have e : ∀ o ∈ hrkObjs, ∀ n ≤ o.size, ∀ i < n, m.dmem.get? ((o.at tb).1 + BitVec.ofNat 64 i) = b.m0.dmem.get? ((o.at tb).1 + BitVec.ofNat 64 i) :=
      fun o ho n hn i hi ↦ hs _ fun hx ↦ (image_off himg ⟨_, Obj.region (setupObj_in setup_sub_all (hrk_setup ho)), ProverAsm.Runtime.inRange_add
        (by rw [Obj.size_at]; omega)⟩).2.2 (.inr (.inr (.inr (stack_call hx))))
    have e1 := e (.static (hrkAvail, 1)) (by decide +kernel) 1 (Nat.le_refl _)
    have e2 := e (.static (hrkInsecure, 1)) (by decide +kernel) 1 (Nat.le_refl _)
    have e3 := e (.static (hrkDevice, 8)) (by decide +kernel) 4 (by decide)
    obtain ⟨⟨v, hv, r1⟩, ⟨w, hw, r2⟩, r3⟩ := hrnd
    exact ⟨⟨v, hv, r1.of_agree e1⟩, ⟨w, hw, r2.of_agree e2⟩, r3.imp (·.of_agree e3) (·.of_agree e3)⟩
  have hro : ∀ p, InRegions (startWrites tb) p → ∀ r ∈ StartK.startRo, ¬ InRange r.1 r.2 p := fun p ⟨w, hw, hp⟩ r hr hq ↦
    startWrites_fixed h.link (startRo_fixed r hr) hw hq hp
  have hro' : ∀ r ∈ startRo, r ∈ StartK.startRo := fun r hr ↦ by
    simp only [startRo, StartK.startRo, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  refine ⟨⟨hrt, hdf, hin, houtp, hco, h6, h7, h8, h9, hst, fun p hp ↦ ?_⟩, hstat, hro,
    ⟨keysPre_here h hstat hrnd' ha, tailPre_here h hla (fun l hl ↦ ?_) ha, fun p ⟨r, hr, hq⟩ ↦ ?_⟩⟩
  · obtain ⟨r, hr, hq⟩ := hsm p hp
    have hb := h.byte hr hq
    have ho := hrun p ⟨r, hr, hq⟩
    rw [hdi, hdx]
    exact ⟨hb.2.1, hb.2.2.2.1, ho.1, ho.2.1, ho.2.2, hb.2.2.1, fun r hr ↦ hro p hp r (hro' r hr)⟩
  · have hm := hla.2.2 l hl
    refine Fragment.apart_of_disjoint hm.2.2.2.2.1 (Nat.succ_pos _) hm.2.1 (by unfold NoWrap; rw [hsp]; omega) fun q hq hx ↦ hnl l hl q hq ?_
    rw [hsp] at hx
    exact Nat.lt_of_lt_of_le hx (by omega)
  · have hf := hrkReads_fixed setup_sub_all r hr
    have ho := hrun p ⟨r, fixed_region hf, hq⟩
    rw [hdi, hdx]
    exact ⟨fun ⟨w, hw, hp⟩ ↦ startWrites_fixed h.link hf hw hq hp, ho.1, ho.2.1⟩

end

end

#guard_axioms staticsContent_same
#guard_axioms startStatics_here
#guard_axioms keysPre_here
#guard_axioms tailPre_here
#guard_axioms startPreK_entry

end ProverAsm.Contract.Prove.EntryImage
