module

public import ProverAsm.StdEntry
public import ProverAsm.Runtime.SetupDefs
public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics

/-!
# What `TOPOLOGY`'s setup reads of the image, from the end statements' premises

`TopologyInitSpec` asks at the setup's entry for the read-only data, the constants' values and the GOT slots that the
setup reads (`TopoImage`), and for the same of `hashmap_random_keys` (`HrkStatics`, `RandomInit`). Here both come from
`ImageData`, `EntryImg` and what these do not give, stated by name:

- `topoImage_of_entry`, `hrkStatics_of_entry`, `randomInit_of_entry`, and `spawnHooksIndex_of_entry` for `POOL`'s
  setup: at a state `m'` of the call, whose memory `m'` keeps the image's bytes, whose stack is within the call's, and
  where the runtime took only its own or unmapped memory (`InCall`). The entry is the case `m' = m`.
- `setupListed`: the image's lists hold each table the setup reads, with its bytes, words and alignment.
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
  have key : ∀ {L : List (Label × List UInt8)}, t ∈ L → (∃ i : Nat, [ProverAsm.Statement.Bus.balanceRodata,
      ProverAsm.Statement.Build.X64.blockLanesTables, ProverAsm.Statement.Build.X64.buildTables,
      ProverAsm.Statement.Whir.X64.calleeTables, ProverAsm.Statement.Bus.clmulRodata,
      ProverAsm.Statement.Commit.X64.commitTables, ProverAsm.Statement.Keccak.firstNonceTables,
      ProverAsm.Statement.Bus.flushesArithRodata, ProverAsm.Statement.Bus.flushesRodata,
      ProverAsm.Statement.Whir.X64.foldRowsTables, ProverAsm.Statement.Keccak.hashManyTables,
      ProverAsm.Statement.Keccak.keccakFTables, ProverAsm.Statement.Build.X64.keccakPaddingTables,
      ProverAsm.Statement.Build.X64.keccakWindowsTables, ProverAsm.Statement.Bus.layoutConsts,
      ProverAsm.Statement.Build.X64.layoutOfTables, ProverAsm.Statement.Keccak.linearTables,
      ProverAsm.Statement.Commit.X64.oodTables, ProverAsm.Statement.Whir.X64.openTables,
      ProverAsm.Statement.Bus.productsIntoRodata, ProverAsm.Statement.Bus.productsRodata,
      ProverAsm.Statement.KeccakGkr.proveLayerTables, ProverAsm.Statement.Whir.X64.recTables,
      ProverAsm.Statement.Commit.X64.runLayersTables, ProverAsm.Statement.Build.X64.runRodata,
      ProverAsm.Statement.Bus.scaledTables, ProverAsm.Statement.Bus.squareRodata,
      ProverAsm.Statement.Commit.X64.standardTables, ProverAsm.Statement.Bus.stateDerivedRodata,
      ProverAsm.Statement.Build.X64.tableFillTables, ProverAsm.Statement.Bus.tableRodata,
      ProverAsm.Statement.Bus.tablesRodata, ProverAsm.Statement.Commit.X64.transformTables,
      ProverAsm.Statement.Commit.X64.twiddleTables, ProverAsm.Statement.Build.X64.unwrittenCellTables,
      ProverAsm.Statement.Build.X64.weightsOfTables, proverConstants, proverRelroTargets][i]? = some L) →
      t ∈ proverRodata := fun ht ⟨_, hL⟩ ↦ by
    rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
    exact ⟨_, List.mem_of_getElem? hL, ht⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact key h ⟨22, rfl⟩
    · exact key h ⟨2, rfl⟩
  · exact key h ⟨36, rfl⟩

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
  vectors : ∀ v ∈ topoVectors, holds v.1 (leWord8 v.2.1 ++ leWord8 v.2.2)
  mounts : ∀ l ∈ topoMountLabels, (bytesOf l).any fun bs ↦ bs[1]? == some 115
  syms : ∀ s ∈ setupSyms, symAt s.1 s.2.1 s.2.2.1 s.2.2.2
  jumps : ∀ j ∈ setupJumps, itemsOf j.1 = some (jumpItems j.2.1 j.2.2)
  empty : (itemsOf topoEmptySet).any fun is ↦
    decide (is[1]? = some (.bytes (List.replicate 24 0)) ∧ ((is.take 1).map RelroItem.size).sum = 8)
  align : ∀ l ∈ topoAligned16 ++ [".LCPI584_9"], (bytesOf l).isSome
  messages : ∀ l ∈ topoMessages, (itemsOf l).isSome

theorem setupListed : SetupListed := by
  constructor <;> decide +kernel

/-- **The alignments the setup needs**, as `tableAlign` gives them. -/
theorem setupAligned : (∀ l ∈ topoAligned16, ProverAsm.Statement.tableAlign l % 16 = 0) ∧
    ProverAsm.Statement.tableAlign ".LCPI584_9" = 32 ∧
    ∀ l ∈ topoMessages, ProverAsm.Statement.tableAlign l % 4 = 0 := by
  decide +kernel

/-- The bytes of a vector constant are its two words. -/
private theorem vector_digits : ∀ v ∈ topoVectors, (v.2.1 < 256 ^ 8 ∧ v.2.2 < 256 ^ 8) ∧ ∀ i < 8,
    (leWord8 v.2.1 ++ leWord8 v.2.2).getD (0 + i) 0 = UInt8.ofNat (v.2.1 / 256 ^ i) ∧
      (leWord8 v.2.1 ++ leWord8 v.2.2).getD (8 + i) 0 = UInt8.ofNat (v.2.2 / 256 ^ i) := by
  decide +kernel

theorem leWord8_length (v : Nat) : (leWord8 v).length = 8 := by
  unfold leWord8
  rw [List.length_map, List.length_range]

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
call's objects, the runtime's memory, its live blocks, the statics' memory `M` and the statics. -/
structure Quiet [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (M : BitVec 64 → Prop) (r : Region) : Prop where
  mapped : Mapped m.dmem r.1 r.2
  noWrap : NoWrap r.1 r.2
  off : ∀ p, InRange r.1 r.2 p → ¬ CallObjects m stackSize unit R buf cap p ∧
    (¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p) ∧ ¬ M p ∧ ¬ InRegions (relroRegions proverData) p

/-- **A region that the call only reads**, at a state `m'` of it with `S` bytes of stack and the runtime at `σ'`: data
memory that does not wrap around, off the stack and the return address, the runtime's memory, the statics' memory `M`
and the statics. -/
structure ReadAt [Kraken.Labels] (S : Nat) (σ' : RtState) (m' : MachineData) (M : BitVec 64 → Prop) (r : Region) :
    Prop where
  mapped : Mapped m'.dmem r.1 r.2
  noWrap : NoWrap r.1 r.2
  off : ∀ p, InRange r.1 r.2 p → ¬ scratchRet m' S p ∧ ¬ σ'.own p ∧ ¬ M p ∧ ¬ InRegions (relroRegions proverData) p

/-- **The GOT slots of the C library's functions that the setup calls** (`setupGotSyms`), at a state `m'`: each a region
the call only reads, holding the function that the loader binds; `statx`'s and `getrandom`'s, weak symbols, holding it or `0`. -/
structure SetupGot [Kraken.Labels] (S : Nat) (σ' : RtState) (m' : MachineData) (M : BitVec 64 → Prop) : Prop where
  slots : ∀ l ∈ setupGotSyms, ReadAt S σ' m' M (gotAddr l, 8)
  bound : ∀ l ∈ topoLibcSyms ++ hrkLibcSyms ++ ["open64"], WordAt m'.dmem (gotAddr l) 8 (addrOf l).toNat
  weak : ∀ l ∈ setupWeakSyms, WeakSlot m' l

/-- **What the end statements' premises do not give of the setup's image**, at the state `m'` where the setup starts,
with `S` bytes of stack and the runtime at `σ'`. OPEN, each a fact of the link or the loader:
- `near`: `relroNear_of_layout`, for a checked layout;
- `placed`: `relroPlaced_of_layout`, for a layout that passes `relroPlaceOk` too. The four messages' alignment and the
  path error's address other than `0` come from it;
- `tlsStatics`: `TlsOffStatics` (`EntryStatics.lean`), lane A;
- `tlsWord`: `LoaderTls`;
- `got`: `setupGot_of_image`. -/
structure SetupOpen [Kraken.Labels] (S : Nat) (σ' : RtState) (m' : MachineData) (M : BitVec 64 → Prop) : Prop where
  near : RelroNear
  placed : RelroPlaced
  tlsStatics : TlsOffStatics
  tlsWord : WordAt m'.dmem (addrOf keysTlsIndexLabel + 8#64) 8 0
  got : SetupGot S σ' m' M

/-! ## The setup's entry -/

section Entry

variable [Kraken.Labels] {σ σ' : RtState} {m m' : MachineData} {stackSize unit S : Nat} {R M Lv : BitVec 64 → Prop}
  {L : ScratchList} {buf tb cell : BitVec 64} {cap off : Nat}

/-- **A state `m'` inside the call entered at `m`**: mapped memory stays mapped, the stack a callee gets is within the
call's objects, and the runtime took only its own memory, unmapped memory or a block live at the entry that the call
freed (a scratch line). -/
structure InCall (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64)
    (cap S : Nat) (σ' : RtState) (m' : MachineData) : Prop where
  kept : Kept m.dmem m'.dmem
  stack : ∀ p, scratchRet m' S p → CallObjects m stackSize unit R buf cap p
  own : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b ∈ σ.live, InRange b.1 b.2 p

omit [Kraken.Labels] in
theorem mapped_at_byte {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) :
    (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hp
  exact h i hi

omit [Kraken.Labels] in
/-- At `m'` a region that was mapped, off the call's objects and off the runtime's memory and live blocks at `m` is
off the callee's stack and the runtime's memory. -/
theorem InCall.offCall (h : InCall σ m stackSize unit R buf cap S σ' m') {a p : BitVec 64} {n : Nat}
    (hm : Mapped m.dmem a n) (hp : InRange a n p) (hc : ¬ CallObjects m stackSize unit R buf cap p)
    (ho : ¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p) : ¬ scratchRet m' S p ∧ ¬ σ'.own p := by
  refine ⟨fun hs ↦ hc (h.stack p hs), fun h' ↦ ?_⟩
  rcases h.own p h' with h' | h' | ⟨b, hb, h'⟩
  · exact ho.1 h'
  · have h1 := mapped_at_byte hm hp
    rw [Option.isNone_iff_eq_none] at h'
    rw [h'] at h1
    exact Bool.false_ne_true h1
  · exact ho.2 b hb h'

/-- A `Quiet` region is one that the call only reads. -/
theorem Quiet.readAt {r : Region} (h : Quiet σ m stackSize unit R buf cap M r)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') : ReadAt S σ' m' M r :=
  ⟨fun i hi ↦ hC.kept _ (h.mapped i hi), h.noWrap, fun p hp ↦ by
    obtain ⟨hc, ho, hM, hD⟩ := h.off p hp
    obtain ⟨h1, h2⟩ := hC.offCall h.mapped hp hc ho
    exact ⟨h1, h2, hM, hD⟩⟩

/-- A region of the image at the entry: mapped, not wrapping around, off the call's objects, the runtime's memory
and its live blocks. -/
theorem image_place (hA : ImageApart σ m stackSize unit R buf cap) {r : Region} (hr : InImage r) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p →
      InRegions imageRegions p ∧ ¬ CallObjects m stackSize unit R buf cap p ∧
        ¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p := by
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
    exact ⟨hI, hA.2.1 _ hI, by rw [hb i]; exact hoff (o + i) (by omega)⟩

/-- A region of the read-only or relocated tables is `Quiet`. -/
theorem quiet_ro (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) {r : Region} (hr : InRo r) :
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
  · exact hA.1.2.2.1 p ⟨r', List.mem_append_right _ h', hp'⟩ h

/-- A setup's GOT slot is one of the image's regions. -/
theorem slot_inImage {l : Label} (hl : l ∈ setupSlotSyms ++ setupWeakSyms) : InImage (gotAddr l, 8) :=
  ⟨Nat.succ_pos 7, _, slot_mem_image (slot_mem hl), 0, Nat.le_of_eq (Nat.zero_add _), (BitVec.add_zero _).symm⟩

/-- A setup's GOT slot is `Quiet`. -/
theorem quiet_slot (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) {l : Label}
    (hl : l ∈ setupSlotSyms ++ setupWeakSyms) : Quiet σ m stackSize unit R buf cap M (gotAddr l, 8) := by
  obtain ⟨hA, -, -, hMS, -⟩ := hE
  obtain ⟨h1, h2, -, h3⟩ := image_place hA (slot_inImage hl)
  exact ⟨h1, h2, fun p hp ↦ ⟨(h3 p hp).2.1, (h3 p hp).2.2, fun h ↦ (hMS p h).2.2 (h3 p hp).1,
    hA.1.2.2.1 p ⟨_, List.mem_append_left _ (slot_mem hl), hp⟩⟩⟩

omit [Kraken.Labels] in
/-- The functions the setup and `hashmap_random_keys` call through a GOT slot are in the end statements' lists. -/
theorem setupGotSyms_slots : (∀ l ∈ setupGotSyms, l ∈ setupSlotSyms ++ setupWeakSyms) ∧
    ∀ l ∈ topoLibcSyms ++ hrkLibcSyms ++ ["open64"], l ∈ setupSlotSyms := by
  decide +kernel

/-- **The setup's GOT slots**, from the end statements' premises on the image (`ImageApart`) and on what the loader binds
(`SetupSlots`, HELD with the text of `setupSlotRegions`). -/
theorem setupGot_of_image (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') (hS : SetupSlots m') : SetupGot S σ' m' M :=
  ⟨fun l hl ↦ (quiet_slot hE (setupGotSyms_slots.1 l hl)).readAt hC, fun l hl ↦ hS.1 l (setupGotSyms_slots.2 l hl),
    hS.2⟩

omit [Kraken.Labels] in
theorem keysTls_mem : keysTlsIndexLabel ∈ tlsIndexSyms := by
  decide +kernel

omit [Kraken.Labels] in
theorem spawnHooksTls_mem : spawnHooksTlsIndexLabel ∈ tlsIndexSyms := by
  decide +kernel

/-- A `tls_index` of the image is `Quiet`. -/
theorem quiet_tls (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hT : TlsOffStatics)
    {l : Label} (hl : l ∈ tlsIndexSyms) : Quiet σ m stackSize unit R buf cap M (addrOf l, 16) := by
  obtain ⟨hA, -, -, hMS, -⟩ := hE
  have hr : InImage (addrOf l, 16) := by
    refine ⟨Nat.succ_pos 15, (addrOf l, 16), ?_, 0, Nat.le_of_eq (Nat.zero_add _),
      (BitVec.add_zero _).symm⟩
    unfold imageRegions ProverAsm.Statement.tlsIndexRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem hl)))))
  obtain ⟨h1, h2, -, h3⟩ := image_place hA hr
  refine ⟨h1, h2, fun p hp ↦ ?_⟩
  obtain ⟨hI, hc, ho⟩ := h3 p hp
  refine ⟨hc, ho, fun h ↦ (hMS p h).2.2 hI, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
  have ha : Apart (addrOf l) 16 q.1 q.2 := hT _ hl q hq
  have hqw : NoWrap q.1 q.2 := (hA.1.1 q (List.mem_append_right _ hq)).2.1
  have a1 := (NativeRustcX64.Sym.inRange_iff h2).mp hp
  have a2 := (NativeRustcX64.Sym.inRange_iff hqw).mp hqp
  unfold Apart at ha
  dsimp only at a1
  omega

/-- A static's bytes are the statics'. -/
theorem data_region {l : Label} {n : Nat} (h : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map RelroItem.size).sum = n) :
    (addrOf l, n) ∈ relroRegions proverData := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) ht

/-- What `hashmap_random_keys` writes are statics. -/
theorem hrkWrites_data {r : Region} (h : r ∈ hrkWrites) : r ∈ relroRegions proverData := by
  simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact data_region (l := hrkDevice) (n := 8) (by decide +kernel)
  · exact data_region (l := hrkAvail) (n := 1) (by decide +kernel)
  · exact data_region (l := hrkInsecure) (n := 1) (by decide +kernel)
  · exact data_region (l := hrkOsFunctions) (n := 8) (by decide +kernel)

/-- A byte that `TOPOLOGY`'s setup writes besides `TOPOLOGY` is the statics' memory's or a static's. -/
theorem topoStatic_data (hM : ∀ p, TlsCells tb cell off p → M p) {p : BitVec 64} (h : InStatics (topoStatics tb) p) :
    M p ∨ InRegions (relroRegions proverData) p := by
  obtain ⟨r, hr, hp⟩ := h
  have hr : r ∈ [(addrOf envLockLabel, 12), (addrOf statxStateLabel, 1), (keysCell tb, keysBytes)] ++
      (addrOf hrkOsFunctions, 8) :: getrandomStatics := hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inr ⟨_, data_region (l := envLockLabel) (n := 12) (by decide +kernel), hp⟩
    · exact .inr ⟨_, data_region (l := statxStateLabel) (n := 1) (by decide +kernel), hp⟩
    · exact .inl (hM p (.inr (.inr (.inr (.inl hp)))))
  · refine .inr ⟨r, hrkWrites_data ?_, hp⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ hr

omit [Kraken.Labels] in
theorem startStatics_listed : ∀ l ∈ startStatics, ∃ t ∈ proverData, t.1 = l.1 ∧
    l.2 ≤ (t.2.map RelroItem.size).sum := by
  decide +kernel

/-- A byte that `POOL`'s setup writes besides `POOL` is the statics' memory's or a static's. -/
theorem spawnStatic_data (hM : ∀ p, TlsCells tb cell off p → M p) {p : BitVec 64} (h : InStatics (spawnStatics tb) p) :
    M p ∨ InRegions (relroRegions proverData) p := by
  obtain ⟨r, hr, hp⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inr ⟨_, data_region (l := spawnMinLabel) (n := 8) (by decide +kernel), hp⟩
    · exact .inr ⟨_, data_region (l := minStackDlsymLabel) (n := 8) (by decide +kernel), hp⟩
    · exact .inr ⟨_, data_region (l := envLockLabel) (n := 12) (by decide +kernel), hp⟩
    · exact .inl (hM p (.inr (.inr (.inr (.inr hp)))))
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, he, hle⟩ := startStatics_listed l hl
    exact .inr ⟨_, data_region ⟨t, ht, he, rfl⟩, Nat.lt_of_lt_of_le hp hle⟩

/-- The regions of a list of labels that the image's lists hold. -/
theorem listed_quiet (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    {r : Label × Nat} (hr : r ∈ setupRegions) : Quiet σ m stackSize unit R buf cap M (addrOf r.1, r.2) :=
  quiet_ro hE (inRo_of_listed (setupListed.regions r hr))

/-! ### The contents, at a state `m'` where the image's bytes are in place -/

section Content

variable (hI : ImageData m')
include hI

theorem setupBytes_at {t : Label × List UInt8} (ht : t ∈ setupBytes) : BytesAt m'.dmem (addrOf t.1) t.2 :=
  (hI.1 _ (bytesOf_mem (beq_iff_eq.mp (setupListed.bytes t ht)))).1

theorem setupSym_at {s : Label × Nat × Nat × Label} (hs : s ∈ setupSyms) :
    WordAt m'.dmem (addrOf s.1 + BitVec.ofNat 64 s.2.2.1) 8 (addrOf s.2.2.2).toNat :=
  symAt_word hI.2 (setupListed.syms s hs)

theorem setupAlign_at {l : Label} (hl : l ∈ topoAligned16 ++ [".LCPI584_9"]) :
    (addrOf l).toNat % ProverAsm.Statement.tableAlign l = 0 := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp (setupListed.align l hl)
  exact (hI.1 _ (bytesOf_mem hb)).2

theorem topoAligned_at {l : Label} (hl : l ∈ topoAligned16) : (addrOf l).toNat % 16 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (setupAligned.1 l hl))
    (Nat.dvd_of_mod_eq_zero (setupAlign_at hI (List.mem_append_left _ hl))))

theorem topoAligned32_at : (addrOf ".LCPI584_9").toNat % 32 = 0 := by
  have h := setupAlign_at hI (List.mem_append_right topoAligned16 (List.mem_singleton_self ".LCPI584_9"))
  rwa [setupAligned.2.1] at h

theorem topoMount_at {l : Label} (hl : l ∈ topoMountLabels) : m'.dmem.get? (addrOf l + 1#64) = some 115 := by
  obtain ⟨bs, hb, h⟩ := (Option.any_eq_true _ _).mp (setupListed.mounts l hl)
  obtain ⟨hlt, h⟩ := List.getElem?_eq_some_iff.mp (beq_iff_eq.mp h)
  have h1 := (hI.1 _ (bytesOf_mem hb)).1 1 hlt
  rw [h] at h1
  exact h1

theorem topoMountFn_at : ∀ i (h : i < topoMountFns.length),
    WordAt m'.dmem (addrOf topoMountTable + BitVec.ofNat 64 (8 * i)) 8 (addrOf topoMountFns[i]).toNat
  | 0, _ => setupSym_at hI (s := (topoMountTable, 0, 0, topoMountFns.getD 0 ""))
      (List.mem_of_getElem? (i := 0) rfl)
  | 1, _ => setupSym_at hI (s := (topoMountTable, 1, 8, topoMountFns.getD 1 ""))
      (List.mem_of_getElem? (i := 1) rfl)
  | 2, _ => setupSym_at hI (s := (topoMountTable, 2, 16, topoMountFns.getD 2 ""))
      (List.mem_of_getElem? (i := 2) rfl)
  | _ + 3, h => absurd h (by simp [topoMountFns])

theorem topoVector_at {v : Label × Nat × Nat} (hv : v ∈ topoVectors) :
    WordAt m'.dmem (addrOf v.1) 8 v.2.1 ∧ WordAt m'.dmem (addrOf v.1 + 8#64) 8 v.2.2 := by
  obtain ⟨⟨hx, hy⟩, hd⟩ := vector_digits v hv
  have hb : BytesAt m'.dmem (addrOf v.1) (leWord8 v.2.1 ++ leWord8 v.2.2) :=
    (hI.1 _ (bytesOf_mem (beq_iff_eq.mp (setupListed.vectors v hv)))).1
  have hlen : (leWord8 v.2.1 ++ leWord8 v.2.2).length = 16 := by
    rw [List.length_append, leWord8_length, leWord8_length]
  have h0 := wordAt_of_bytes hb (o := 0) (n := 8) (by omega) hx fun i hi ↦ (hd i hi).1
  have h8 := wordAt_of_bytes hb (o := 8) (n := 8) (by omega) hy fun i hi ↦ (hd i hi).2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0, h8⟩

theorem topoEmpty_at {i : Nat} (hi : i < 3) :
    WordAt m'.dmem (addrOf topoEmptySet + BitVec.ofNat 64 (8 * (i + 1))) 8 0 := by
  obtain ⟨is, hs, h⟩ := (Option.any_eq_true _ _).mp setupListed.empty
  have h := of_decide_eq_true h
  have hb := relro_bytes (hI.2 _ (itemsOf_mem hs)) h.1 h.2
  have hw := wordAt_of_bytes hb (o := 8 * i) (n := 8) (v := 0)
    (by rw [List.length_replicate]; omega) (by decide) (zeros24_words i hi)
  rwa [ProverAsm.Runtime.add_ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at hw

end Content

theorem topoMessage_at (hP : RelroPlaced) {l : Label} (hl : l ∈ topoMessages) : (addrOf l).toNat % 4 = 0 := by
  obtain ⟨is, hs⟩ := Option.isSome_iff_exists.mp (setupListed.messages l hl)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (setupAligned.2.2 l hl))
    (Nat.dvd_of_mod_eq_zero (hP _ (itemsOf_mem hs)).2))

/-- The bytes that `TOPOLOGY`'s setup only reads are none that it writes. -/
theorem topoReads_at (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') (hO : SetupOpen S σ' m' M) {r : Region}
    (hr : r ∈ topoImageReads) : Mapped m'.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p →
      ¬ scratchRet m' S p ∧ ¬ σ'.own p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧ ¬ InStatics (topoStatics tb) p := by
  have hM : ∀ p, TlsCells tb cell off p → M p := hE.2.1.2.2.2.2.2.2.2.2.2.2.2
  have hq : ReadAt S σ' m' M r := by
    unfold topoImageReads at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact hO.got.slots l (List.mem_append_left _ (List.mem_append_left _ hl))
      · rw [List.mem_singleton.mp hr]
        exact (quiet_tls hE hO.tlsStatics keysTls_mem).readAt hC
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (listed_quiet hE (List.mem_append_left _ ht)).readAt hC
  refine ⟨hq.mapped, hq.noWrap, fun p hp ↦ ?_⟩
  obtain ⟨hs, ho, hm, hd⟩ := hq.off p hp
  exact ⟨hs, ho, fun h ↦ hd ⟨_, data_region (l := topologyLabel) (n := 24) (by decide +kernel), h⟩,
    fun h ↦ (topoStatic_data hM h).elim hm hd⟩

/-- **What `TOPOLOGY`'s setup reads of the image**, at a state `m'` of the call. -/
theorem topoImage_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hI : ImageData m') (hC : InCall σ m stackSize unit R buf cap S σ' m')
    (hO : SetupOpen S σ' m' M) : TopoImage S σ' tb m' := by
  have hB : ∀ {t}, t ∈ setupBytes → BytesAt m'.dmem (addrOf t.1) t.2 := fun h ↦ setupBytes_at hI h
  have b0 := hB (t := (topoTemplateLabel, topoTemplate)) List.mem_cons_self
  have b1 := hB (t := (".Lanon.0f363c1c2085502831f1e7e323c26323.199", topoUtf8Widths))
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have b2 := hB (t := (".Lanon.0f363c1c2085502831f1e7e323c26323.194", topoDigits))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have w3 := setupSym_at hI (s := (topoStrWriteTable, 2, 24, topoWriteStr)) (List.mem_of_getElem? (i := 3) rfl)
  have w4 := setupSym_at hI (s := (hrkOsTable, 1, 8,
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind")) (List.mem_of_getElem? (i := 4) rfl)
  have j0 := jumpTab_of hI.2 hO.near (setupListed.jumps (".LJTI1108_0", 4, _) (List.mem_of_getElem? (i := 0) rfl))
  have j1 := jumpTab_of hI.2 hO.near (setupListed.jumps (".LJTI977_0", 6, _) (List.mem_of_getElem? (i := 1) rfl))
  have g : ∀ l ∈ topoLibcSyms, WordAt m'.dmem (gotAddr l) 8 (addrOf l).toNat := fun l hl ↦
    hO.got.bound l (List.mem_append_left _ (List.mem_append_left _ hl))
  exact ⟨fun r hr ↦ topoReads_at hE hC hO hr, g, hO.got.weak _ (List.mem_cons_of_mem _ List.mem_cons_self), hO.tlsWord, fun l hl ↦ topoAligned_at hI hl,
    topoAligned32_at hI, fun l hl ↦ topoMessage_at hO.placed hl, fun l hl ↦ topoMount_at hI hl, topoMountFn_at hI,
    b0, b1, b2, fun s hs ↦ hB (t := s) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))),
    fun v hv ↦ topoVector_at hI hv, w3, fun i hi ↦ topoEmpty_at hI hi, w4, j0, j1⟩

/-- **What `hashmap_random_keys` writes is in place**, at a state `m'` of the call. -/
theorem hrkStatics_of_entry (hA : ImageApart σ m stackSize unit R buf cap)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') : HrkStatics S σ' m' := by
  intro r hr
  have hI : r ∈ imageRegions := List.mem_append_right _ (hrkWrites_data hr)
  obtain ⟨h1, h2, -, h3⟩ := hA.1.1 r hI
  exact ⟨fun i hi ↦ hC.kept _ (h1 i hi), h2, fun i hi ↦
    hC.offCall h1 (ProverAsm.Runtime.inRange_add hi)
      (hA.2.1 _ ⟨r, hI, ProverAsm.Runtime.inRange_add hi⟩) (h3 i hi)⟩

/-- The functions `hashmap_random_keys` reaches through a GOT slot besides the runtime's. -/
def hrkGotSyms : List Label := hrkLibcSyms ++ ["getrandom", "open64"]

omit [Kraken.Labels] in
/-- They are in the end statements' lists. -/
theorem hrkGotSyms_slots : ∀ l ∈ hrkGotSyms, l ∈ setupSlotSyms ++ setupWeakSyms := by
  decide +kernel

/-- **A region that `hashmap_random_keys` only reads** is in a read-only or relocated table, or is a GOT slot. -/
theorem hrkReads_cases {r : Region} (hr : r ∈ hrkReads) : InRo r ∨ ∃ l ∈ hrkGotSyms, r = (gotAddr l, 8) := by
  have hreg : ∀ {t : Label × Nat}, t ∈ [((".LCPI1124_0", 16) : Label × Nat), (".LJTI1119_0", 152),
      (".LJTI1119_1", 152), (hrkOsTable, 24), (hrkDeviceVtable, 40)] → InRo (addrOf t.1, t.2) :=
    fun h ↦ inRo_of_listed (setupListed.regions _ (List.mem_append_right _ h))
  unfold hrkReads hrkImageReads at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨-, r', hr', o, ho, e⟩ := hreg (List.mem_of_getElem? (i := 4) rfl)
        exact .inl ⟨Nat.succ_pos 7, r', hr', o + 32, by simp only at ho ⊢; omega, by
          show addrOf hrkDeviceVtable + BitVec.ofNat 64 32 = _
          rw [show addrOf hrkDeviceVtable = r'.1 + BitVec.ofNat 64 o from e, ProverAsm.Runtime.add_ofNat_add]⟩
      · exact .inl (hreg (List.mem_of_getElem? (i := 3) rfl))
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      refine .inr ⟨l, ?_, rfl⟩
      rcases List.mem_append.mp hl with hl | hl
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_singleton.mp hl ▸ List.mem_cons_self)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · exact .inl (hreg (List.mem_of_getElem? (i := 1) rfl))
    · exact .inl (hreg (List.mem_of_getElem? (i := 2) rfl))
    · exact .inl (hreg (List.mem_of_getElem? (i := 0) rfl))

/-- The regions `hashmap_random_keys` only reads are in the image. -/
theorem hrkReads_image {r : Region} (hr : r ∈ hrkReads) : InImage r := by
  rcases hrkReads_cases hr with h | ⟨l, hl, rfl⟩
  · exact h.image
  · exact slot_inImage (hrkGotSyms_slots l hl)

/-- The regions `hashmap_random_keys` only reads, none empty. -/
theorem hrkReads_readAt (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') {r : Region} (hr : r ∈ hrkReads) :
    0 < r.2 ∧ ReadAt S σ' m' M r := by
  rcases hrkReads_cases hr with h | ⟨l, hl, rfl⟩
  · exact ⟨h.1, (quiet_ro hE h).readAt hC⟩
  · exact ⟨Nat.succ_pos 7, (quiet_slot hE (hrkGotSyms_slots l hl)).readAt hC⟩

omit [Kraken.Labels] in
theorem hrkWrites_labels : ([hrkDevice, hrkAvail, hrkInsecure, hrkOsFunctions] : List Label).Pairwise (· ≠ ·) := by
  decide +kernel

/-- What `hashmap_random_keys` writes: regions pairwise apart. -/
theorem hrkWrites_apart (hS : ImageSectionsApart) :
    hrkWrites.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hl := hrkWrites_labels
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
  exact ⟨⟨statics_apart hS hD hV n1, statics_apart hS hD hN n2, statics_apart hS hD hF n3⟩,
    ⟨statics_apart hS hV hN n4, statics_apart hS hV hF n5⟩, statics_apart hS hN hF n6⟩

theorem hrkWrites_pos {w : Region} (hw : w ∈ hrkWrites) : 0 < w.2 := by
  simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _

/-- `hashmap_random_keys`' image facts (`HrkImage`). -/
theorem hrkImage_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hI : ImageData m') (hC : InCall σ m stackSize unit R buf cap S σ' m')
    (hO : SetupOpen S σ' m' M) (hsp : (rspOf m').toNat % 16 = 8) : HrkImage m' := by
  have hmap : ∀ r ∈ hrkReads, Mapped m'.dmem r.1 r.2 := fun r hr ↦ (hrkReads_readAt hE hC hr).2.mapped
  have g : ∀ w ∈ hrkWrites, GotApart w.1 w.2 := fun w hw ↦
    (hE.1.1.1 w (List.mem_append_right _ (hrkWrites_data hw))).2.2.1
  have o := hO.got.bound "open64" (List.mem_append_right _ (List.mem_singleton_self _))
  have j0 := jumpTab_of hI.2 hO.near hrkJumps_listed.1
  have j1 := jumpTab_of hI.2 hO.near hrkJumps_listed.2
  have c := hmap (addrOf ".LCPI1124_0", 16) (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl))
  have t := hmap (addrOf hrkOsTable, 24)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl)))
  refine ⟨hsp, g, o, j0, j1, c, t, fun h ↦ ?_⟩
  obtain ⟨is, hs⟩ := Option.isSome_iff_exists.mp (setupListed.messages hrkPathError List.mem_cons_self)
  have h0 := (hO.placed _ (itemsOf_mem hs)).1
  rw [show addrOf hrkPathError = 0 from h] at h0
  exact absurd h0 (Nat.lt_irrefl 0)

/-- **`hashmap_random_keys`' entry facts**, at a state `m'` of the call where its statics are valid (`StaticsOk`'s
clause at the entry, its own post after an earlier call) and RSP is `8` modulo `16`. -/
theorem randomInit_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hI : ImageData m') (hC : InCall σ m stackSize unit R buf cap S σ' m')
    (hO : SetupOpen S σ' m' M) (hR : RandomStatics m'.dmem)
    (hsp : (rspOf m').toNat % 16 = 8) : RandomInit S σ' m' := by
  have hsafe := hE.1.1
  have hw := hrkStatics_of_entry hE.1 hC
  have w6 := setupSym_at hI (s := (hrkDeviceVtable, 2, 32, hrkDeviceClosure)) (List.mem_of_getElem? (i := 6) rfl)
  have w5 := setupSym_at hI (s := (hrkOsTable, 2, 16, hrkIsInterrupted)) (List.mem_of_getElem? (i := 5) rfl)
  have g : ∀ l ∈ hrkLibcSyms, WordAt m'.dmem (gotAddr l) 8 (addrOf l).toNat := fun l hl ↦
    hO.got.bound l (List.mem_append_left _ (List.mem_append_right _ hl))
  have a : ∀ w ∈ hrkWrites, ∀ r ∈ hrkReads, Apart w.1 w.2 r.1 r.2 := fun w hwr r hr ↦ by
    obtain ⟨h0, hq⟩ := hrkReads_readAt hE hC hr
    have hwn := (hsafe.1 w (List.mem_append_right _ (hrkWrites_data hwr))).2.1
    exact apart_of_disjoint hwn hq.noWrap (hrkWrites_pos hwr) h0 fun i hi hin ↦
      (hq.off _ hin).2.2.2 ⟨w, hrkWrites_data hwr, ProverAsm.Runtime.inRange_add hi⟩
  have p : ∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m' S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ'.own (r.1 + BitVec.ofNat 64 i) := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact (hw r hr).2
    · obtain ⟨-, hq⟩ := hrkReads_readAt hE hC hr
      refine ⟨hq.noWrap, fun i hi ↦ ?_⟩
      obtain ⟨hs, ho, -⟩ := hq.off _ (ProverAsm.Runtime.inRange_add (a := r.1) hi)
      exact ⟨hs, ho⟩
  exact ⟨hR, w6, w5, ⟨g, hO.got.weak _ List.mem_cons_self⟩, hrkWrites_apart hsafe.2, a, p, hrkImage_of_entry hE hI hC hO hsp⟩

/-- **`SPAWN_HOOKS`' `tls_index` at the entry of `POOL`'s setup**, at a state `m'` of the call: its place from the
image's (`ImageApart`), its offset word (`hw`) from the loader (`LoaderTls.spawnHooks`, held). -/
theorem spawnHooksIndex_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hC : InCall σ m stackSize unit R buf cap S σ' m') (hT : TlsOffStatics)
    (hw : WordAt m'.dmem (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0) : SpawnHooksIndex S σ' tb m' := by
  have hM : ∀ p, TlsCells tb cell off p → M p := hE.2.1.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3⟩ := (quiet_tls hE hT spawnHooksTls_mem).readAt hC
  refine ⟨h1, h2, hw, fun q hq ↦ ?_⟩
  obtain ⟨hs, ho, hm, hd⟩ := h3 q hq
  exact ⟨hs, ho, fun h ↦ (spawnStatic_data hM h).elim hm hd,
    fun h ↦ hd ⟨_, data_region (l := poolLabel) (n := 16) (by decide +kernel), h⟩⟩

end Entry

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupListed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupAligned
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupGot_of_image
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.spawnHooksIndex_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topoImage_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.hrkStatics_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.randomInit_of_entry
