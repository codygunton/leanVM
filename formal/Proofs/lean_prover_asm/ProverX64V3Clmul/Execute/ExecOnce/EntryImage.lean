module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Commit.X64.StandardFrob
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Execute.ExecOnce.EntryPlace

/-!
# What `segments::run`'s read-only data hold, from the loaded image

The words `SegRunImage` asks, from the image's bytes and words (`ImageData`: `TableDataAt` of each table of
`proverRodata`, `RelroAt` of each of `proverRelro`):

- a word of a table's bytes (`wordAt_of_bytes`), a label's word of a relocated table (`relro_sym`), a jump
  table's entry (`rel32_word`), which is its target's offset truncated to 32 bits: its sign extension is the
  offset only where the target is within `2^31` of the table (`Rel32Near`);
- the vtables, hashbrown's empty table, `walk::<Mem>`'s and the fixups' jump tables, `KECCAK`'s handler's
  own constants.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-! ## Words of tables -/

theorem getD_of_lt' {α : Type} {l : List α} {i : Nat} {a : α} (h : i < l.length) : l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The word of `n` bytes at offset `o` of the bytes `bs` at `a`. -/
theorem wordAt_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {o n v : Nat} (ho : o + n ≤ bs.length) (hv : v < 256 ^ n)
    (hb : ∀ i < n, bs.getD (o + i) 0 = UInt8.ofNat (v / 256 ^ i)) :
    WordAt d (a + BitVec.ofNat 64 o) n v :=
  ProverAsm.Runtime.wordAt_of_digits hv fun i hi ↦ by
    have hlt : o + i < bs.length := by omega
    have e := hb i hi
    rw [getD_of_lt' hlt] at e
    rw [ProverAsm.Runtime.add_ofNat_add, h (o + i) hlt, e]

/-- The word of the label `s`, item `k` of a relocated table, at the items' offset `o`. -/
theorem relro_sym [Kraken.Labels] {d : DataMem} {l s : Label} {items : List RelroItem} {k o : Nat}
    (h : RelroAt d (l, items)) (hk : items[k]? = some (.sym s))
    (ho : ((items.take k).map RelroItem.size).sum = o) :
    WordAt d (addrOf l + BitVec.ofNat 64 o) 8 (addrOf s).toNat := by
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hk
  have h' : ∀ k (hk : k < items.length), RelroItemAt d (addrOf l)
      (addrOf l + BitVec.ofNat 64 ((items.take k).map RelroItem.size).sum) items[k] := h
  have hw := h' k hlt
  rw [e, ho] at hw
  exact hw

/-- The bytes `bs`, item `k` of a relocated table, at the items' offset `o`. -/
theorem relro_bytes [Kraken.Labels] {d : DataMem} {l : Label} {bs : List UInt8}
    {items : List RelroItem} {k o : Nat} (h : RelroAt d (l, items))
    (hk : items[k]? = some (.bytes bs)) (ho : ((items.take k).map RelroItem.size).sum = o) :
    BytesAt d (addrOf l + BitVec.ofNat 64 o) bs := by
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hk
  have h' : ∀ k (hk : k < items.length), RelroItemAt d (addrOf l)
      (addrOf l + BitVec.ofNat 64 ((items.take k).map RelroItem.size).sum) items[k] := h
  have hw := h' k hlt
  rw [e, ho] at hw
  exact hw

theorem rel32_sum : ∀ (ls : List Label) (j : Nat), j ≤ ls.length →
    (((ls.map RelroItem.rel32).take j).map RelroItem.size).sum = 4 * j
  | _, 0, _ => by simp
  | [], _ + 1, h => absurd h (by simp)
  | l :: ls, j + 1, h => by
    have ih := rel32_sum ls j (Nat.le_of_succ_le_succ h)
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons, RelroItem.size, ih]
    omega

/-- **An entry of a relative jump table**: target `j`'s offset from the table, truncated to 32 bits. -/
theorem rel32_word [Kraken.Labels] {d : DataMem} {l : Label} {ls : List Label}
    (h : RelroAt d (l, ls.map RelroItem.rel32)) {j : Nat} (hj : j < ls.length) :
    WordAt d (addrOf l + BitVec.ofNat 64 (4 * j)) 4 ((addrOf ls[j] - addrOf l).setWidth 32).toNat := by
  have h' : ∀ k (hk : k < (ls.map RelroItem.rel32).length), RelroItemAt d (addrOf l)
      (addrOf l + BitVec.ofNat 64 (((ls.map RelroItem.rel32).take k).map RelroItem.size).sum)
      (ls.map RelroItem.rel32)[k] := h
  have hw := h' j (by rw [List.length_map]; exact hj)
  rw [rel32_sum ls j (Nat.le_of_lt hj), List.getElem_map] at hw
  exact hw

/-- **The label `l` is within `2^31` bytes of the table `t`**: its offset from the table is the sign extension
of its low 32 bits, which a relative jump table holds (`movslq` reads it back). -/
def Rel32Near [Kraken.Labels] (t l : Label) : Prop :=
  ((addrOf l - addrOf t).setWidth 32).signExtend 64 = addrOf l - addrOf t

/-- **Every relative word of the image's tables is near its table** (`Rel32Near`, entry by entry): a fact about
the linked layout, which `ImageData` does not give (its word is the truncated offset). -/
def RelroNear [Kraken.Labels] : Prop :=
  ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 → Rel32Near t.1 l

/-- **Every relocated table is off the address `0` and aligned** (`tableAlign`, the assembly's `.p2align` for the
tables whose addresses the code tags). A fact of the link: `relro_placed` (`ProverAsm/LinkedRelro.lean`), on an
accepted ELF. -/
def RelroPlaced [Kraken.Labels] : Prop :=
  ∀ t ∈ proverRelro, 0 < (addrOf t.1).toNat ∧ (addrOf t.1).toNat % ProverAsm.Statement.tableAlign t.1 = 0

/-- A relative jump table's targets are near it. -/
theorem RelroNear.jt [Kraken.Labels] (h : RelroNear) {l : Label} {ls : List Label}
    (ht : (l, ls.map RelroItem.rel32) ∈ proverRelro) : ∀ s ∈ ls, Rel32Near l s :=
  fun _ hs ↦ h _ ht _ (List.mem_map_of_mem (f := RelroItem.rel32) hs)

/-! ## Vtables -/

section Vt

variable [Kraken.Labels] {d : DataMem} {l once call : Label}

/-- A vtable's `call` word. -/
theorem vt_call (h : RelroAt d (l, vtItems once call)) :
    WordAt d (addrOf l + BitVec.ofNat 64 vtableCall) 8 (addrOf call).toNat :=
  relro_sym (k := 3) h rfl rfl

/-- A vtable's 48 bytes are a region of the image's relocated tables. -/
theorem vt_ro (h : (l, vtItems once call) ∈ proverRelro) : InRo (addrOf l, vtableCall + 8) :=
  inRo_relro (N := 48) h rfl (by decide) (by decide)

/-- A vtable's `call` word is one. -/
theorem vtCall_ro (h : (l, vtItems once call) ∈ proverRelro) :
    InRo (addrOf l + BitVec.ofNat 64 vtableCall, 8) :=
  inRo_relroAt (N := 48) h rfl (by decide) (by decide)

end Vt

theorem vtHead_words : (∀ i < 8, vtHead.getD (0 + i) 0 = UInt8.ofNat (0 / 256 ^ i)) ∧
    (∀ i < 8, vtHead.getD (8 + i) 0 = UInt8.ofNat (8 / 256 ^ i)) ∧
    ∀ i < 8, vtHead.getD (16 + i) 0 = UInt8.ofNat (8 / 256 ^ i) := by
  decide +kernel

/-- **The segment worker's job's vtable.** -/
theorem segWorkerVt_of_image [Kraken.Labels] {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t) :
    SegWorkerVtAt d := by
  have hv := h _ segWorkerVt_relro
  have hb := relro_bytes (k := 0) (o := 0) hv rfl rfl
  rw [BitVec.add_zero] at hb
  obtain ⟨w0, w8, w16⟩ := vtHead_words
  have h0 := wordAt_of_bytes hb (o := 0) (n := 8) (v := 0) (by decide) (by decide) w0
  rw [BitVec.add_zero] at h0
  exact ⟨h0, wordAt_of_bytes hb (o := 8) (n := 8) (v := 8) (by decide) (by decide) w8,
    wordAt_of_bytes hb (o := 16) (n := 8) (v := 8) (by decide) (by decide) w16,
    relro_sym (k := 1) hv rfl rfl, relro_sym (k := 2) hv rfl rfl, vt_call hv⟩

theorem zeros24_words : ∀ i < 3, ∀ j < 8,
    (List.replicate 24 (0 : UInt8)).getD (8 * i + j) 0 = UInt8.ofNat (0 / 256 ^ j) := by
  decide +kernel

/-- **hashbrown's empty `RawTable`.** -/
theorem emptyRawTable_of_image [Kraken.Labels] {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t) :
    EmptyRawTableAt d := by
  have ht := h _ emptyTable_relro
  have h0 := relro_sym (k := 0) (o := 0) ht rfl rfl
  rw [BitVec.add_zero] at h0
  have hb := relro_bytes (k := 1) (o := 8) ht rfl rfl
  refine ⟨h0, fun i hi ↦ ?_⟩
  have hw := wordAt_of_bytes hb (o := 8 * i) (n := 8) (v := 0)
    (by rw [List.length_replicate]; omega) (by decide) (zeros24_words i hi)
  rwa [ProverAsm.Runtime.add_ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at hw

/-! ## Jump tables -/

/-- **`walk::<Mem>`'s jump tables**, where they are placed and near the code. -/
theorem jtAt_of_image [Host] {d : DataMem} {k : Nat} (h : ∀ t ∈ proverRelro, RelroAt d t)
    (hP : ∀ t < 3, Mapped d (addrOf (jtLabel t)) (4 * jtSize t) ∧
      NoWrap (addrOf (jtLabel t)) (4 * jtSize t))
    (hnear : ∀ t < 3, ∀ l ∈ memJt t, Rel32Near (jtLabel t) l) (hp : Placed ExecuteMem.code k) :
    JtAt d k := by
  intro t ht
  refine ⟨(hP t ht).1, (hP t ht).2, fun j hj ↦ ?_⟩
  have hj' : j < (memJt t).length := by rw [memJt_length t ht]; exact hj
  have hl := memJt_code t ht j hj
  rw [getD_of_lt' hj'] at hl
  have hn : ((addrOf (memJt t)[j] - addrOf (jtLabel t)).setWidth 32).signExtend 64 =
      addrOf (memJt t)[j] - addrOf (jtLabel t) := hnear t ht _ (List.getElem_mem hj')
  refine ⟨_, rel32_word (h _ (memJt_relro t ht)) hj', ?_⟩
  rw [hn, ← hp.label hl, BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

/-- **The fixups' jump table's entries**, near the code. -/
theorem fixupsJT_of_image [Kraken.Labels] {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t)
    (hnear : ∀ l ∈ fixupsArms, Rel32Near fixupsJT l) : ∀ i < 6, JTEntryAt d i := by
  intro i hi
  have hi' : i < fixupsArms.length := hi
  have hn : ((addrOf fixupsArms[i] - addrOf fixupsJT).setWidth 32).signExtend 64 =
      addrOf fixupsArms[i] - addrOf fixupsJT := hnear _ (List.getElem_mem hi')
  refine ⟨_, rel32_word (h _ fixupsJT_relro) hi', ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hn, fixupsArm, getD_of_lt' hi']
  exact BitVec.sub_add_cancel _ _

/-! ## `KECCAK`'s handler's constants -/

theorem keccakCellBytes_words : ∀ c < 17, ∀ i < 8,
    keccakCellBytes.getD (16 * c + i) 0 =
        UInt8.ofNat ((ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).1 / 256 ^ i) ∧
      keccakCellBytes.getD (16 * c + 8 + i) 0 =
        UInt8.ofNat ((ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).2 / 256 ^ i) := by
  decide +kernel

theorem keccakCells_lt : ∀ c < 17, (ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).1 < 256 ^ 8 ∧
    (ProverAsm.Model.Execute.keccakCells.getD c (0, 0)).2 < 256 ^ 8 := by
  decide +kernel

/-- **`KECCAK`'s handler's read-only data**: its own three objects and its callee `place_value`'s pools. -/
theorem keccakConsts_of_image [Kraken.Labels] {d : DataMem}
    (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) : KeccakConsts d := by
  have hc : BytesAt d (addrOf cellPartsLabel) keccakCellBytes := (h _ cellParts_mem).1
  have hz : BytesAt d (addrOf zeroWordLabel) (List.replicate 24 0) := (h _ zeroWord_mem).1
  refine ⟨fun c hlt ↦ ?_, (h _ rc_mem).1, fun i hi ↦ ?_,
    fun t ht ↦ h _ (placeValue_mem ht).1⟩
  · have h17 : c < 17 := hlt
    have hw := keccakCellBytes_words c h17
    have hv := keccakCells_lt c h17
    rw [getD_of_lt' hlt] at hw hv
    exact ⟨wordAt_of_bytes hc (by rw [keccakCellBytes_length]; omega) hv.1 fun i hi ↦ (hw i hi).1,
      wordAt_of_bytes hc (by rw [keccakCellBytes_length]; omega) hv.2 fun i hi ↦ (hw i hi).2⟩
  · exact wordAt_of_bytes hz (by rw [List.length_replicate]; omega) (by decide)
      (zeros24_words i hi)

/-! ## The static empty group and the seeds' pool -/

/-- The static empty group is apart from the seeds' pool: their bytes differ (`EMPTY`, `DELETED`). -/
theorem groupPool_of_image [Kraken.Labels] {d : DataMem}
    (h : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    (h1 : NoWrap (addrOf SegRun.Args.emptyGroupLabel) 16)
    (h2 : NoWrap (addrOf SegRun.Args.seedsPoolLabel) 16) :
    Apart (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16 := by
  have b1 : BytesAt d (addrOf SegRun.Args.emptyGroupLabel) (List.replicate 16 (0xFF : UInt8)) :=
    (h _ emptyGroup_mem).1
  have b2 : BytesAt d (addrOf SegRun.Args.seedsPoolLabel) (List.replicate 16 (0x80 : UInt8)) :=
    (h _ seedsPool_mem).1
  refine apart_of_disjoint h1 h2 (by decide) (by decide) fun i hi hin ↦ ?_
  obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.InRange.offset hin
  have e1 := b1 i (by rw [List.length_replicate]; exact hi)
  have e2 := b2 j (by rw [List.length_replicate]; exact hj)
  rw [e, e1, Option.some.injEq, List.getElem_replicate, List.getElem_replicate] at e2
  exact absurd e2 (by decide)

end

end ProverX64V3Clmul.Execute.ExecOnce
