module

public import ProverAsm.StdEntry
public import ProverAsm.Runtime.SetupDefs
public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics

/-!
# What `TOPOLOGY`'s setup reads of the image, from the end statements' premises

`TopologyInitSpec` asks at the setup's entry for the read-only data, the constants' values and the GOT slots that the
setup reads (`TopoImage`), and for the same of `hashmap_random_keys` (`HrkStatics`, `RandomInit`). Here both come from
`ImageData`, `EntryImg` and what these do not give, stated by name:

- `topoImage_of_entry`, `hrkStatics_of_entry`, `randomInit_of_entry`: at a state `m'` of the call, whose memory `m'`
  keeps the image's bytes, whose stack is within the call's, and where the runtime took only its own or unmapped memory
  (`InCall`). The entry is the case `m' = m`.
- `SetupListed`: the image's lists hold each table the setup reads, with its bytes, words and alignment. A closed fact
  about lists. It is false today, for the tables in `setupMissing` only, all read by code that is not ingested yet.
  When it is, `decide +kernel` proves `SetupListed`. `setupListed_now` checks the rest today.
- `SetupOpen`: what no list can give. Each field names its producer. A hypothesis, not a premise of an end statement.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)

@[expose] public section

/-! ## The image's lists -/

/-- The lists of `proverRodata` that hold tables of the setup. -/
def setupRodata : List (Label × List UInt8) :=
  ProverAsm.Statement.Whir.X64.recTables ++ ProverAsm.Statement.Build.X64.buildTables ++ proverConstants

theorem setupRodata_sub {t : Label × List UInt8} (h : t ∈ setupRodata) : t ∈ proverRodata := by
  have key : ∀ {L : List (Label × List UInt8)}, t ∈ L → (∃ i, [ProverAsm.Statement.Bus.balanceRodata,
      ProverAsm.Statement.Build.X64.blockLanesTables, ProverAsm.Statement.Build.X64.buildTables,
      ProverAsm.Statement.Whir.X64.calleeTables, ProverAsm.Statement.Bus.clmulRodata,
      ProverAsm.Statement.Commit.X64.commitTables, ProverAsm.Statement.Keccak.firstNonceTables,
      ProverAsm.Statement.Bus.flushesArithRodata, ProverAsm.Statement.Bus.flushesRodata,
      ProverAsm.Statement.Whir.X64.foldRowsTables, ProverAsm.Statement.Keccak.hashManyTables,
      ProverAsm.Statement.Keccak.keccakFTables, ProverAsm.Statement.Build.X64.keccakPaddingTables,
      ProverAsm.Statement.Build.X64.keccakWindowsTables, ProverAsm.Statement.Bus.layoutConsts,
      ProverAsm.Statement.Keccak.linearTables, ProverAsm.Statement.Commit.X64.oodTables,
      ProverAsm.Statement.Whir.X64.openTables, ProverAsm.Statement.Bus.productsIntoRodata,
      ProverAsm.Statement.Bus.productsRodata, ProverAsm.Statement.Whir.X64.recTables,
      ProverAsm.Statement.Commit.X64.runLayersTables, ProverAsm.Statement.Build.X64.runRodata,
      ProverAsm.Statement.Bus.squareRodata, ProverAsm.Statement.Commit.X64.standardTables,
      ProverAsm.Statement.Bus.stateDerivedRodata, ProverAsm.Statement.Build.X64.tableFillTables,
      ProverAsm.Statement.Bus.tableRodata, ProverAsm.Statement.Bus.tablesRodata,
      ProverAsm.Statement.Commit.X64.transformTables, ProverAsm.Statement.Commit.X64.twiddleTables,
      ProverAsm.Statement.Build.X64.unwrittenCellTables, proverConstants, proverRelroTargets][i]? = some L) →
      t ∈ proverRodata := fun ht ⟨_, hL⟩ ↦ by
    rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
    exact ⟨_, List.mem_of_getElem? hL, ht⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact key h ⟨20, rfl⟩
    · exact key h ⟨2, rfl⟩
  · exact key h ⟨32, rfl⟩

/-- The bytes the image's lists give the table `l`. -/
def bytesOf (l : Label) : Option (List UInt8) := (setupRodata.find? (·.1 == l)).map (·.2)

/-- The items the image's lists give the relocated table `l`. -/
def itemsOf (l : Label) : Option (List RelroItem) := (proverRelro.find? (·.1 == l)).map (·.2)

theorem bytesOf_mem {l : Label} {bs : List UInt8} (h : bytesOf l = some bs) : (l, bs) ∈ proverRodata := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some ht
  obtain rfl : t.1 = l := by simpa using hl
  exact setupRodata_sub (List.mem_of_find?_eq_some ht)

theorem itemsOf_mem {l : Label} {is : List RelroItem} (h : itemsOf l = some is) : (l, is) ∈ proverRelro := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hl := List.find?_some ht
  obtain rfl : t.1 = l := by simpa using hl
  exact List.mem_of_find?_eq_some ht

/-- The table `l` is the image's, of `n` bytes or more, not empty. -/
def listed (r : Label × Nat) : Bool :=
  decide (0 < r.2) && (((bytesOf r.1).any fun bs ↦ decide (r.2 ≤ bs.length)) ||
    (itemsOf r.1).any fun is ↦ decide (r.2 ≤ (is.map RelroItem.size).sum))

/-- Item `k` of the relocated table `l`, at the offset `o`, is the address of `s`. -/
def symAt (l : Label) (k o : Nat) (s : Label) : Bool :=
  (itemsOf l).any fun is ↦ decide (is[k]? = some (.sym s) ∧ ((is.take k).map RelroItem.size).sum = o)

/-- The table `l` holds `bs`. -/
def holds (l : Label) (bs : List UInt8) : Bool := bytesOf l == some bs

/-- The bytes of the tables whose values the setup needs. -/
def setupBytes : List (Label × List UInt8) :=
  (topoTemplateLabel, topoTemplate) :: (".Lanon.0f363c1c2085502831f1e7e323c26323.199", topoUtf8Widths) ::
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", topoDigits) :: topoStrings

/-- The relative jump tables of the setup: each table, its number of entries, its targets. -/
def setupJumps : List (Label × Nat × (Nat → Label)) :=
  [(".LJTI1108_0", 4, fun i ↦ [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i ""),
    (".LJTI977_0", 6, fun i ↦ [".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11",
      ".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11"].getD i ""),
    (".LJTI1119_0", 38, hrkJump), (".LJTI1119_1", 38, hrkJumpSys)]

/-- The items of a relative jump table of `n` entries. -/
def jumpItems (n : Nat) (target : Nat → Label) : List RelroItem := ((List.range n).map target).map .rel32

/-- The words of relocated tables the setup reads: the table, the item, its offset, the symbol. -/
def setupSyms : List (Label × Nat × Nat × Label) :=
  [(topoMountTable, 0, 0, topoMountFns.getD 0 ""), (topoMountTable, 1, 8, topoMountFns.getD 1 ""),
    (topoMountTable, 2, 16, topoMountFns.getD 2 ""), (topoStrWriteTable, 2, 24, topoWriteStr),
    (hrkOsTable, 1, 8, "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind"),
    (hrkOsTable, 2, 16, hrkIsInterrupted), (hrkDeviceVtable, 2, 32, hrkDeviceClosure)]

/-- The regions of the image's tables that the setup and `hashmap_random_keys` read, besides `tls_index` words and GOT
slots; the vtable's `call_mut` word is in its first 40 bytes. -/
def setupRegions : List (Label × Nat) :=
  topoImageOwn ++ topoImageCallees ++
    [(".LCPI1124_0", 16), (".LJTI1119_0", 152), (".LJTI1119_1", 152), (hrkOsTable, 24), (hrkDeviceVtable, 40)]

/-- **The image's lists hold what the setup reads.** -/
structure SetupListed : Prop where
  regions : ∀ r ∈ setupRegions, listed r
  bytes : ∀ t ∈ setupBytes, holds t.1 t.2
  mounts : ∀ l ∈ topoMountLabels, (bytesOf l).any fun bs ↦ bs[1]? == some 115
  syms : ∀ s ∈ setupSyms, symAt s.1 s.2.1 s.2.2.1 s.2.2.2
  jumps : ∀ j ∈ setupJumps, itemsOf j.1 = some (jumpItems j.2.1 j.2.2)
  empty : (itemsOf topoEmptySet).any fun is ↦
    decide (is[1]? = some (.bytes (List.replicate 24 0)) ∧ ((is.take 1).map RelroItem.size).sum = 8)
  align : ∀ l ∈ topoAligned16 ++ [".LCPI584_9"], (bytesOf l).isSome
  align16 : ∀ l ∈ topoAligned16, ProverAsm.Statement.tableAlign l % 16 = 0
  align32 : ProverAsm.Statement.tableAlign ".LCPI584_9" = 32

/-- **The tables the image's lists do not hold today**: only code that is not ingested yet reads them. -/
def setupMissing : List Label :=
  [topoMountTable,
    ".Lanon.d74135bdccc798679365a46b1d65ca28.131", ".Lanon.d74135bdccc798679365a46b1d65ca28.132",
    ".Lanon.d74135bdccc798679365a46b1d65ca28.476", ".Lanon.d74135bdccc798679365a46b1d65ca28.477",
    ".Lanon.d74135bdccc798679365a46b1d65ca28.215", ".LCPI1115_0", ".LCPI1115_1", ".LCPI1115_2", ".LCPI1115_3",
    ".LCPI1115_4", ".LCPI1125_0", ".LCPI1110_0", ".LCPI1117_0", ".LCPI859_0", ".LCPI55_0",
    ".Lswitch.table._RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind", topoStrWriteTable,
    ".LJTI1108_0", ".LJTI977_0", ".LCPI1124_0"]

/-- **What is missing is exactly `setupMissing`.** -/
theorem setupMissing_eq : (setupRegions.filter fun r ↦ !listed r).map (·.1) = setupMissing := by
  decide +kernel

/-- **The rest of `SetupListed` holds today**, for each table that is not missing. -/
theorem setupListed_now :
    (∀ t ∈ setupBytes, t.1 ∉ setupMissing → holds t.1 t.2) ∧
    (∀ l ∈ topoMountLabels, l ∉ setupMissing → (bytesOf l).any fun bs ↦ bs[1]? == some 115) ∧
    (∀ s ∈ setupSyms, s.1 ∉ setupMissing → symAt s.1 s.2.1 s.2.2.1 s.2.2.2) ∧
    (∀ l ∈ topoAligned16, l ∉ setupMissing → ProverAsm.Statement.tableAlign l % 16 = 0) ∧
    ProverAsm.Statement.tableAlign ".LCPI584_9" = 32 := by
  decide +kernel

/-- `hashmap_random_keys`' two jump tables are listed. -/
theorem hrkJumps_listed : itemsOf ".LJTI1119_0" = some (jumpItems 38 hrkJump) ∧
    itemsOf ".LJTI1119_1" = some (jumpItems 38 hrkJumpSys) := by
  decide +kernel

/-! ## Words of the lists' tables -/

section Words

variable [Kraken.Labels] {d : DataMem}

theorem symAt_word (hR : ∀ t ∈ proverRelro, RelroAt d t) {l s : Label} {k o : Nat} (h : symAt l k o s) :
    WordAt d (addrOf l + BitVec.ofNat 64 o) 8 (addrOf s).toNat := by
  obtain ⟨is, hi, h⟩ := (Option.any_eq_true _ _).mp h
  have h := of_decide_eq_true h
  exact relro_sym (hR _ (itemsOf_mem hi)) h.1 h.2

theorem jumpTab_of (hR : ∀ t ∈ proverRelro, RelroAt d t) (hN : RelroNear) {t : Label} {n : Nat}
    {target : Nat → Label} (h : itemsOf t = some (jumpItems n target)) : JumpTab d t n target := by
  intro i hi
  have hm := itemsOf_mem h
  have hi' : i < ((List.range n).map target).length := by rwa [List.length_map, List.length_range]
  have e : ((List.range n).map target)[i] = target i := by rw [List.getElem_map, List.getElem_range]
  have hw := rel32_word (hR _ hm) hi'
  have hn := hN.jt hm _ (List.getElem_mem hi')
  rw [e] at hw hn
  have hn' : ((addrOf (target i) - addrOf t).setWidth 32).signExtend 64 = addrOf (target i) - addrOf t := hn
  refine ⟨_, hw, ?_⟩
  show addrOf t + ((addrOf (target i) - addrOf t).setWidth 32).signExtend 64 = addrOf (target i)
  rw [hn', BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

/-- A listed table, as a region of the image's read-only and relocated tables. -/
theorem inRo_of_listed {r : Label × Nat} (h : listed r) : InRo (addrOf r.1, r.2) := by
  obtain ⟨l, n⟩ := r
  unfold listed at h
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at h
  obtain ⟨h0, h | h⟩ := h
  · obtain ⟨bs, hb, hn⟩ := (Option.any_eq_true _ _).mp h
    have hn := of_decide_eq_true hn
    exact ⟨h0, (addrOf l, bs.length), List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length))
        (bytesOf_mem hb)), 0, by rw [Nat.zero_add]; exact hn, (BitVec.add_zero _).symm⟩
  · obtain ⟨is, hi, hn⟩ := (Option.any_eq_true _ _).mp h
    exact inRo_relro (itemsOf_mem hi) rfl (of_decide_eq_true hn) h0

end Words

/-! ## The open facts -/

/-- The functions the setup and `hashmap_random_keys` call through a GOT slot. -/
def setupGotSyms : List Label := topoLibcSyms ++ ["statx"] ++ hrkLibcSyms ++ ["open64"]

/-- **A region that nothing in the call writes**: at the entry `m` it is data memory that does not wrap around, off the
call's objects, the runtime's memory, the statics' memory `M` and the statics. -/
structure Quiet [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (M : BitVec 64 → Prop) (r : Region) : Prop where
  mapped : Mapped m.dmem r.1 r.2
  noWrap : NoWrap r.1 r.2
  off : ∀ p, InRange r.1 r.2 p → ¬ CallObjects m stackSize unit R buf cap p ∧ ¬ σ.own p ∧ ¬ M p ∧
    ¬ InRegions (relroRegions proverData) p

/-- **What the end statements' premises do not give of the setup's image**, at the entry `m` and, for the words, in the
memory `d` where the setup starts. OPEN, each a fact of the link or the loader:
- `near`: `relroNear_of_layout`, for a checked layout;
- `tlsStatics`: `TlsOffStatics` (`EntryStatics.lean`), lane A;
- `tlsWord`: `LoaderTls`, held, not in the end statements;
- `slots`, `bound`, `statx`: the loader binds the C library's functions in their GOT slots. `RtPre` states this of
  `runtimeSyms` only. No producer; on a linked file the F2 loader facts (`LoaderImage`) cover those of its list;
- `messages`: the linker keeps the 8-byte alignment of std's constant error messages. `ImageData` states alignments of
  the read-only tables only, not of the relocated ones. No producer;
- `pathError`: no table is at the address `0`. No producer. -/
structure SetupOpen [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  near : RelroNear
  tlsStatics : TlsOffStatics
  tlsWord : WordAt d (addrOf keysTlsIndexLabel + 8#64) 8 0
  slots : ∀ l ∈ setupGotSyms, Quiet σ m stackSize unit R buf cap M (gotAddr l, 8)
  bound : ∀ l ∈ topoLibcSyms ++ hrkLibcSyms ++ ["open64"], WordAt d (gotAddr l) 8 (addrOf l).toNat
  statx : WordAt d (gotAddr "statx") 8 (addrOf "statx").toNat ∨ WordAt d (gotAddr "statx") 8 0
  messages : ∀ l ∈ topoMessages, (addrOf l).toNat % 4 = 0
  pathError : addrOf hrkPathError ≠ 0

/-! ## The setup's entry -/

section Entry

variable [Kraken.Labels] {σ σ' : RtState} {m m' : MachineData} {stackSize unit S : Nat} {R M Lv : BitVec 64 → Prop}
  {buf tb cell : BitVec 64} {cap off : Nat}

/-- **A state `m'` inside the call entered at `m`**: mapped memory stays mapped, the stack a callee gets is within the
call's objects, and the runtime took only its own or unmapped memory. -/
structure InCall (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64)
    (cap S : Nat) (σ' : RtState) (m' : MachineData) : Prop where
  kept : Kept m.dmem m'.dmem
  stack : ∀ p, scratchRet m' S p → CallObjects m stackSize unit R buf cap p
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

omit [Kraken.Labels] in
theorem mapped_at_byte {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) :
    (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
  exact h i hi

omit [Kraken.Labels] in
/-- At `m'` a region that was mapped, off the call's objects and off the runtime's memory at `m` is off the callee's
stack and the runtime's memory. -/
theorem InCall.off (h : InCall σ m stackSize unit R buf cap S σ' m') {a p : BitVec 64} {n : Nat}
    (hm : Mapped m.dmem a n) (hp : InRange a n p) (hc : ¬ CallObjects m stackSize unit R buf cap p)
    (ho : ¬ σ.own p) : ¬ scratchRet m' S p ∧ ¬ σ'.own p := by
  refine ⟨fun hs ↦ hc (h.stack p hs), fun h' ↦ ?_⟩
  rcases h.own p h' with h' | h'
  · exact ho h'
  · have h1 := mapped_at_byte hm hp
    rw [Option.isNone_iff_eq_none] at h'
    rw [h'] at h1
    exact Bool.false_ne_true h1

/-- A region of the image at the entry: mapped, not wrapping around, off the call's objects and the runtime's memory. -/
theorem image_place (hA : ImageApart σ m stackSize unit R buf cap) {r : Region} (hr : InImage r) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p →
      InRegions imageRegions p ∧ ¬ CallObjects m stackSize unit R buf cap p ∧ ¬ σ.own p := by
  obtain ⟨-, r', hr', o, ho, e⟩ := hr
  obtain ⟨hmap, hnw, hgot, hoff⟩ := hA.1.1 r' hr'
  have hb : ∀ i, r.1 + BitVec.ofNat 64 i = r'.1 + BitVec.ofNat 64 (o + i) := fun i ↦ by
    rw [e, ProverAsm.Runtime.add_ofNat_add]
  refine ⟨fun i hi ↦ ?_, ?_, fun l hl i hi hin ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hb i]
    exact hmap (o + i) (by omega)
  · unfold NoWrap at hnw ⊢
    rw [e]
    have h1 := BitVec.toNat_add r'.1 (BitVec.ofNat 64 o)
    have h2 := Nat.mod_le (r'.1.toNat + (BitVec.ofNat 64 o).toNat) (2 ^ 64)
    have h3 : (BitVec.ofNat 64 o).toNat ≤ o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    omega
  · rw [e] at hin
    exact hgot l hl i hi (ProverAsm.Runtime.InRange.of_off hnw ho hin)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
    have hI : InRegions imageRegions (r.1 + BitVec.ofNat 64 i) :=
      ⟨r', hr', by rw [hb i]; exact ProverAsm.Runtime.inRange_add (by omega)⟩
    exact ⟨hI, hA.2 _ hI, by rw [hb i]; exact (hoff (o + i) (by omega)).1⟩

/-- A region of the read-only or relocated tables is `Quiet`. -/
theorem quiet_ro (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m) {r : Region} (hr : InRo r) :
    Quiet σ m stackSize unit R buf cap M r := by
  obtain ⟨hA, -, -, hMS, -⟩ := hE
  obtain ⟨h1, h2, -, h3⟩ := image_place hA hr.image
  refine ⟨h1, h2, fun p hp ↦ ?_⟩
  obtain ⟨hI, hc, ho⟩ := h3 p hp
  refine ⟨hc, ho, fun h ↦ (hMS p h).2.2 hI, fun h ↦ ?_⟩
  obtain ⟨-, r', hr', o, hle, e⟩ := hr
  have hp' : InRange r'.1 r'.2 p := by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
    rw [e, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  rcases List.mem_append.mp hr' with h' | h'
  · obtain ⟨q, hq, hqp⟩ := h
    exact hA.1.2.1 p ⟨r', h', hp'⟩ ⟨q, List.mem_append_right _ hq, hqp⟩
  · exact hA.1.2.2.1 p ⟨r', h', hp'⟩ h

theorem keysTls_mem : keysTlsIndexLabel ∈ tlsIndexSyms := by
  decide +kernel

/-- `KEYS`' `tls_index` is `Quiet`. -/
theorem quiet_tls (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m) (hT : TlsOffStatics) :
    Quiet σ m stackSize unit R buf cap M (addrOf keysTlsIndexLabel, 16) := by
  obtain ⟨hA, -, -, hMS, -⟩ := hE
  have hr : InImage (addrOf keysTlsIndexLabel, 16) := by
    refine ⟨Nat.succ_pos 15, (addrOf keysTlsIndexLabel, 16), ?_, 0, Nat.le_of_eq (Nat.zero_add _),
      (BitVec.add_zero _).symm⟩
    unfold imageRegions ProverAsm.Statement.tlsIndexRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem keysTls_mem))))
  obtain ⟨h1, h2, -, h3⟩ := image_place hA hr
  refine ⟨h1, h2, fun p hp ↦ ?_⟩
  obtain ⟨hI, hc, ho⟩ := h3 p hp
  refine ⟨hc, ho, fun h ↦ (hMS p h).2.2 hI, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
  have ha : Apart (addrOf keysTlsIndexLabel) 16 q.1 q.2 := hT _ keysTls_mem q hq
  have hqw : NoWrap q.1 q.2 := (hA.1.1 q (List.mem_append_right _ hq)).2.1
  have a1 := (NativeRustcX64.Sym.inRange_iff h2).mp hp
  have a2 := (NativeRustcX64.Sym.inRange_iff hqw).mp hqp
  unfold Apart at ha
  omega

/-- A static's bytes are the statics'. -/
theorem data_region {l : Label} {n : Nat} (h : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map RelroItem.size).sum = n) :
    (addrOf l, n) ∈ relroRegions proverData := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) ht

/-- A byte of std's private statics is the statics' memory's or a static's. -/
theorem stdStatic_data (hM : ∀ p, TlsCells tb cell off p → M p) {p : BitVec 64} (h : StdStatic tb p) :
    M p ∨ InRegions (relroRegions proverData) p := by
  obtain ⟨r, hr, hp⟩ := h
  simp only [stdStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨_, data_region (l := spawnMinLabel) (n := 8) (by decide +kernel), hp⟩
  · exact .inr ⟨_, data_region (l := threadIdCounterLabel) (n := 8) (by decide +kernel), hp⟩
  · exact .inr ⟨_, data_region (l := minStackDlsymLabel) (n := 8) (by decide +kernel), hp⟩
  · exact .inr ⟨_, data_region (l := envLockLabel) (n := 12) (by decide +kernel), hp⟩
  · exact .inr ⟨_, data_region (l := statxStateLabel) (n := 1) (by decide +kernel), hp⟩
  · exact .inr ⟨_, data_region (l := dtorsKeyLabel) (n := 16) (by decide +kernel),
      Nat.lt_of_lt_of_le hp (Nat.le_add_right 8 8)⟩
  · exact .inl (hM p (.inr (.inr (.inr (.inr hp)))))

/-- What `hashmap_random_keys` writes are statics. -/
theorem hrkWrites_data {r : Region} (h : r ∈ hrkWrites) : r ∈ relroRegions proverData := by
  simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact data_region (l := hrkDevice) (n := 8) (by decide +kernel)
  · exact data_region (l := hrkAvail) (n := 1) (by decide +kernel)
  · exact data_region (l := hrkInsecure) (n := 1) (by decide +kernel)
  · exact data_region (l := hrkOsFunctions) (n := 8) (by decide +kernel)

/-- The regions of a list of labels that the image's lists hold. -/
theorem listed_quiet (hL : SetupListed) (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m)
    {r : Label × Nat} (hr : r ∈ setupRegions) : Quiet σ m stackSize unit R buf cap M (addrOf r.1, r.2) :=
  quiet_ro hE (inRo_of_listed (hL.regions r hr))

/-- **What `TOPOLOGY`'s setup reads of the image**, at a state `m'` of the call. -/
theorem topoImage_of_entry (hL : SetupListed) (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m)
    (hI : ImageData m') (hC : InCall σ m stackSize unit R buf cap S σ' m')
    (hO : SetupOpen σ m stackSize unit R buf cap M m'.dmem) : TopoImage S σ' tb m' := by
  have hM : ∀ p, TlsCells tb cell off p → M p := hE.2.1.2.2.2.2.2.2.2.2.2.2.2
  have hq : ∀ r ∈ topoImageReads, Quiet σ m stackSize unit R buf cap M r := by
    intro r hr
    unfold topoImageReads at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact hO.slots l (List.mem_append_left _ (List.mem_append_left _ hl))
      · obtain rfl := List.mem_singleton.mp hr
        exact quiet_tls hE hO.tlsStatics
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact listed_quiet hL hE (List.mem_append_left _ ht)
  have hal : ∀ {l : Label}, l ∈ topoAligned16 ++ [".LCPI584_9"] →
      (addrOf l).toNat % ProverAsm.Statement.tableAlign l = 0 := fun hl ↦ by
    obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp (hL.align _ hl)
    exact (hI.1 _ (bytesOf_mem hb)).2
  have hbytes : ∀ t ∈ setupBytes, BytesAt m'.dmem (addrOf t.1) t.2 := fun t ht ↦ by
    have h : bytesOf t.1 = some t.2 := beq_iff_eq.mp (hL.bytes t ht)
    exact (hI.1 _ (bytesOf_mem h)).1
  have hsym : ∀ s ∈ setupSyms, WordAt m'.dmem (addrOf s.1 + BitVec.ofNat 64 s.2.2.1) 8 (addrOf s.2.2.2).toNat :=
    fun s hs ↦ symAt_word hI.2 (hL.syms s hs)
  unfold TopoImage
  refine ⟨fun r hr ↦ ?_, fun l hl ↦ hO.bound l (List.mem_append_left _ (List.mem_append_left _ hl)), hO.statx,
    hO.tlsWord, fun l hl ↦ ?_, ?_, hO.messages, fun l hl ↦ ?_, fun i hi ↦ ?_,
    hbytes _ List.mem_cons_self, hbytes _ (List.mem_cons_of_mem _ List.mem_cons_self),
    hbytes _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun s hs ↦ hbytes s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))),
    hsym _ (List.mem_of_getElem? (i := 3) rfl), fun i hi ↦ ?_, hsym _ (List.mem_of_getElem? (i := 4) rfl),
    jumpTab_of hI.2 hO.near (hL.jumps _ (List.mem_of_getElem? (i := 0) rfl)),
    jumpTab_of hI.2 hO.near (hL.jumps _ (List.mem_of_getElem? (i := 1) rfl))⟩
  · obtain ⟨h1, h2, h3⟩ := hq r hr
    refine ⟨fun i hi ↦ hC.kept _ (h1 i hi), h2, fun p hp ↦ ?_⟩
    obtain ⟨hc, ho, hm, hd⟩ := h3 p hp
    obtain ⟨hs, ho'⟩ := hC.off h1 hp hc ho
    refine ⟨hs, ho', fun h ↦ hd ⟨_, data_region (l := topologyLabel) (n := 24) (by decide +kernel), h⟩,
      fun h ↦ hm (hM p (.inr (.inr (.inr (.inl h))))), fun h ↦ ?_, fun w hw h ↦ hd ⟨w, hrkWrites_data hw, h⟩⟩
    rcases stdStatic_data hM h with h | h
    · exact hm h
    · exact hd h
  · have h1 := Nat.dvd_of_mod_eq_zero (hal (List.mem_append_left _ hl))
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (hL.align16 l hl)) h1)
  · have h1 := hal (List.mem_append_right topoAligned16 (List.mem_singleton_self ".LCPI584_9"))
    rwa [hL.align32] at h1
  · obtain ⟨bs, hb, h⟩ := (Option.any_eq_true _ _).mp (hL.mounts l hl)
    obtain ⟨hlt, h⟩ := List.getElem?_eq_some_iff.mp (beq_iff_eq.mp h)
    have h1 := (hI.1 _ (bytesOf_mem hb)).1 1 hlt
    rw [h] at h1
    exact h1
  · match i, hi with
    | 0, _ => exact hsym _ (List.mem_of_getElem? (i := 0) rfl)
    | 1, _ => exact hsym _ (List.mem_of_getElem? (i := 1) rfl)
    | 2, _ => exact hsym _ (List.mem_of_getElem? (i := 2) rfl)
    | _ + 3, h => exact absurd h (by simp [topoMountFns])
  · obtain ⟨is, hs, h⟩ := (Option.any_eq_true _ _).mp hL.empty
    have h := of_decide_eq_true h
    have hb := relro_bytes (hI.2 _ (itemsOf_mem hs)) h.1 h.2
    have hw := wordAt_of_bytes hb (o := 8 * i) (n := 8) (v := 0)
      (by rw [List.length_replicate]; omega) (by decide) (zeros24_words i hi)
    rwa [ProverAsm.Runtime.add_ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at hw

/-- **What `hashmap_random_keys` writes is in place**, at a state `m'` of the call. -/
theorem hrkStatics_of_entry (hA : ImageApart σ m stackSize unit R buf cap)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') : HrkStatics S σ' m' := by
  intro r hr
  have hI := List.mem_append_right (ProverAsm.Statement.tlsIndexRegions (tlsIndexSyms.map addrOf) ++
    ProverAsm.Statement.tableRegions proverRodata ++ relroRegions proverRelro) (hrkWrites_data hr)
  obtain ⟨h1, h2, -, h3⟩ := hA.1.1 r hI
  exact ⟨fun i hi ↦ hC.kept _ (h1 i hi), h2, fun i hi ↦
    hC.off h1 (ProverAsm.Runtime.inRange_add hi)
      (hA.2 _ ⟨r, hI, ProverAsm.Runtime.inRange_add hi⟩) (h3 i hi).1⟩

/-- The regions `hashmap_random_keys` only reads are `Quiet`, and not empty. -/
theorem hrkReads_quiet (hL : SetupListed) (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m)
    {d : DataMem} (hO : SetupOpen σ m stackSize unit R buf cap M d) {r : Region} (hr : r ∈ hrkReads) :
    0 < r.2 ∧ Quiet σ m stackSize unit R buf cap M r := by
  have hreg : ∀ {l : Label} {n : Nat}, (l, n) ∈ setupRegions → Quiet σ m stackSize unit R buf cap M (addrOf l, n) :=
    fun h ↦ listed_quiet hL hE h
  have hlast : ∀ {t : Label × Nat}, t ∈ [((".LCPI1124_0", 16) : Label × Nat), (".LJTI1119_0", 152),
      (".LJTI1119_1", 152), (hrkOsTable, 24), (hrkDeviceVtable, 40)] → t ∈ setupRegions :=
    fun h ↦ List.mem_append_right _ h
  unfold hrkReads hrkImageReads at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨Nat.succ_pos 7, quiet_ro hE ?_⟩
        obtain ⟨-, r', hr', o, ho, e⟩ := inRo_of_listed (hL.regions _ (hlast (List.mem_of_getElem? (i := 4) rfl)))
        exact ⟨Nat.succ_pos 7, r', hr', o + 32, by simp only at ho ⊢; omega, by
          show addrOf hrkDeviceVtable + BitVec.ofNat 64 32 = _
          rw [show addrOf hrkDeviceVtable = r'.1 + BitVec.ofNat 64 o from e, ProverAsm.Runtime.add_ofNat_add]⟩
      · exact ⟨Nat.succ_pos 23, hreg (hlast (List.mem_of_getElem? (i := 3) rfl))⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact ⟨Nat.succ_pos 7, hO.slots l (List.mem_append_left _ (List.mem_append_right _ hl))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨Nat.succ_pos 7, hO.slots _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
    · exact ⟨Nat.succ_pos 151, hreg (hlast (List.mem_of_getElem? (i := 1) rfl))⟩
    · exact ⟨Nat.succ_pos 151, hreg (hlast (List.mem_of_getElem? (i := 2) rfl))⟩
    · exact ⟨Nat.succ_pos 15, hreg (hlast (List.mem_of_getElem? (i := 0) rfl))⟩

theorem hrkWrites_labels : ([hrkDevice, hrkAvail, hrkInsecure, hrkOsFunctions] : List Label).Pairwise (· ≠ ·) := by
  decide +kernel

/-- **`hashmap_random_keys`' entry facts**, at a state `m'` of the call where its statics are valid (`StaticsOk`'s
clause at the entry, its own post after an earlier call) and RSP is `8` modulo `16`. -/
theorem randomInit_of_entry (hL : SetupListed) (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m)
    (hI : ImageData m') (hC : InCall σ m stackSize unit R buf cap S σ' m')
    (hO : SetupOpen σ m stackSize unit R buf cap M m'.dmem) (hR : RandomStatics m'.dmem)
    (hsp : (rspOf m').toNat % 16 = 8) : RandomInit S σ' m' := by
  have hsafe := hE.1.1
  have hw := hrkStatics_of_entry hE.1 hC
  have hrd := fun r hr ↦ hrkReads_quiet hL hE hO (r := r) hr
  have hsym : ∀ s ∈ setupSyms, WordAt m'.dmem (addrOf s.1 + BitVec.ofNat 64 s.2.2.1) 8 (addrOf s.2.2.2).toNat :=
    fun s hs ↦ symAt_word hI.2 (hL.syms s hs)
  have hwI : ∀ r ∈ hrkWrites, r ∈ imageRegions := fun r hr ↦ List.mem_append_right _ (hrkWrites_data hr)
  have hmap : ∀ r ∈ hrkReads, Mapped m'.dmem r.1 r.2 := fun r hr i hi ↦ hC.kept _ ((hrd r hr).2.mapped i hi)
  refine ⟨hR, hsym _ (List.mem_of_getElem? (i := 6) rfl), hsym _ (List.mem_of_getElem? (i := 5) rfl),
    fun l hl ↦ hO.bound l (List.mem_append_left _ (List.mem_append_right _ hl)), ?_, fun w hwr r hr ↦ ?_,
    fun r hr ↦ ?_, hsp, fun w hwr ↦ (hsafe.1 w (hwI w hwr)).2.2.1,
    hO.bound _ (List.mem_append_right _ (List.mem_singleton_self _)),
    jumpTab_of hI.2 hO.near hrkJumps_listed.1, jumpTab_of hI.2 hO.near hrkJumps_listed.2,
    hmap (addrOf ".LCPI1124_0", 16) (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)),
    hmap (addrOf hrkOsTable, 24) (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))),
    hO.pathError⟩
  · have hl := hrkWrites_labels
    have ap : ∀ {l l' : Label} {n n' : Nat},
        (∃ t ∈ proverData, t.1 = l ∧ (t.2.map RelroItem.size).sum = n) →
        (∃ t ∈ proverData, t.1 = l' ∧ (t.2.map RelroItem.size).sum = n') → l ≠ l' →
        Apart (addrOf l) n (addrOf l') n' := fun h h' hne ↦ statics_apart hsafe.2 h h' hne
    have hD : ∃ t ∈ proverData, t.1 = hrkDevice ∧ (t.2.map RelroItem.size).sum = 8 := by decide +kernel
    have hV : ∃ t ∈ proverData, t.1 = hrkAvail ∧ (t.2.map RelroItem.size).sum = 1 := by decide +kernel
    have hN : ∃ t ∈ proverData, t.1 = hrkInsecure ∧ (t.2.map RelroItem.size).sum = 1 := by decide +kernel
    have hF : ∃ t ∈ proverData, t.1 = hrkOsFunctions ∧ (t.2.map RelroItem.size).sum = 8 := by decide +kernel
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true] at hl
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hl
    show List.Pairwise _ [(addrOf hrkDevice, 8), (addrOf hrkAvail, 1), (addrOf hrkInsecure, 1),
      (addrOf hrkOsFunctions, 8)]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨ap hD hV n1, ap hD hN n2, ap hD hF n3⟩, ⟨ap hV hN n4, ap hV hF n5⟩, ap hN hF n6⟩
  · obtain ⟨h0, hq⟩ := hrd r hr
    have hwn := (hsafe.1 w (hwI w hwr)).2.1
    have hw0 : 0 < w.2 := by
      simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hwr
      rcases hwr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
    exact apart_of_disjoint hwn hq.noWrap hw0 h0 fun i hi hin ↦
      (hq.off _ hin).2.2.2 ⟨w, hrkWrites_data hwr, ProverAsm.Runtime.inRange_add hi⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact ⟨(hw r hr).2.1, (hw r hr).2.2⟩
    · obtain ⟨-, h1, h2, h3⟩ := hrd r hr
      refine ⟨h2, fun i hi ↦ ?_⟩
      have hp := ProverAsm.Runtime.inRange_add (a := r.1) hi
      obtain ⟨hc, ho, -⟩ := h3 _ hp
      exact hC.off h1 hp hc ho

end Entry

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupMissing_eq
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupListed_now
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topoImage_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.hrkStatics_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.randomInit_of_entry
