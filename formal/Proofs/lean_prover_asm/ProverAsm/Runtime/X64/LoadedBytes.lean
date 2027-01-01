module

public import ProverAsm.Runtime.X64.LinkedPremises
import ProverAsm.Heavy

/-!
# The read-only bytes of the loaded image, from the file and one rule of the loader

`FileAt I d` and the mapped part of `HeldApart.held` and `ObjectsAt.held`, for the objects of `I` that are bytes of a
read-only segment.

- `TablesIn f T`: the file `f` has the bytes of each table of `T` at its label's address, in a segment that is not
  writable. `tablesIn_of_verify` gives it for the read-only tables of a file that the checker accepts.
- `ReadOnlyLoaded f d`: **the one hypothesis on the process.** In the memory `d`, each byte of a segment that is not
  writable is the file's.
- `Image.plain T`: the objects of `I` that lie in a table of `T`. `fileAt_plain`, `mapped_plain`: their bytes, and that
  they are data memory.
- `Image.rest T`: all others: the relocated words (`slots`), the jump tables, and the objects in a segment that is
  writable until the loader has relocated it. `fileAt_of_rest`, `held_of_rest` name them as what is left.

The loader's rule does not give that an object is off the runtime, the heap, the stack and the call's objects
(`OffRun`): `held_of_rest` takes it.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt tableAlign tableRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The file has each table of `T` at its label**, in a segment that is not writable. -/
def TablesIn [Kraken.Labels] (f : File) (T : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ T, f.isReadOnly (addrOf t.1).toNat t.2.length = true ∧
    ∃ s, f.vaddrToSlice (addrOf t.1).toNat t.2.length = some s ∧ s.data.toList = t.2

/-- **The loader's rule for read-only segments**, a hypothesis on the process: at the state with the memory `d`, each
file byte of a readable `PT_LOAD` segment that is not writable is in memory at its address. `d` is the model's memory,
at the file's own addresses: the process has the byte at the load base plus that address. -/
def ReadOnlyLoaded (f : File) (d : DataMem) : Prop :=
  ∀ p ∈ f.loadSegments, p.pFlags &&& PF_R ≠ 0 → p.pFlags &&& PF_W = 0 → ∀ i < p.pFilesz, ∀ b,
    f.bytes.data[p.pOffset + i]? = some b → d.get? (BitVec.ofNat 64 (p.pVaddr + i)) = some b

/-- The bytes `bs` are at the offset `o` of a table of `T` with the label `l`. -/
def bytesIn (T : List (Label × List UInt8)) (l : Label) (o : Nat) (bs : List UInt8) : Bool :=
  T.any fun t ↦ t.1 == l && (t.2.drop o).take bs.length == bs

/-- A table of `T` with the label `l` has at least `n` bytes. -/
def sizeIn (T : List (Label × List UInt8)) (l : Label) (n : Nat) : Bool :=
  T.any fun t ↦ t.1 == l && Nat.ble n t.2.length

end

@[expose] public section

/-- **The objects of `I` in a table of `T`**: tables, parts, and bytes whose values no contract asks. -/
def _root_.ProverAsm.Contract.Prove.EntryImage.Image.plain (T : List (Label × List UInt8)) (I : Image) : Image where
  tables := I.tables.filter fun t ↦ bytesIn T t.1 0 t.2
  parts := I.parts.filter fun p ↦ bytesIn T p.1 p.2.1 p.2.2
  reads := I.reads.filter fun r ↦ sizeIn T r.1 r.2

/-- **The other read-only objects of `I`**, with every relocated word and jump table. -/
def _root_.ProverAsm.Contract.Prove.EntryImage.Image.rest (T : List (Label × List UInt8)) (I : Image) : Image where
  tables := I.tables.filter fun t ↦ !bytesIn T t.1 0 t.2
  parts := I.parts.filter fun p ↦ !bytesIn T p.1 p.2.1 p.2.2
  reads := I.reads.filter fun r ↦ !sizeIn T r.1 r.2
  slots := I.slots
  jumps := I.jumps

end

public section

section
variable [Kraken.Labels] {f : File} {d : DataMem} {T : List (Label × List UInt8)} {I : Image} {σ : RtState}
  {n unit cap : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {m : MachineData}

omit [Kraken.Labels] in
/-- Fewer tables. -/
theorem TablesIn.mono [Kraken.Labels] {T' : List (Label × List UInt8)} (h : TablesIn f T) (hs : T' ⊆ T) : TablesIn f T' :=
  fun t ht ↦ h t (hs ht)

/-- **A table's bytes in memory.** -/
theorem bytes_of_loaded (hT : TablesIn f T) (hL : ReadOnlyLoaded f d) {t : Label × List UInt8} (ht : t ∈ T) :
    BytesAt d (addrOf t.1) t.2 := by
  obtain ⟨hro, s, hs, hb⟩ := hT t ht
  intro i hi
  unfold File.isReadOnly File.vaddrFlags at hro
  unfold File.vaddrToSlice at hs
  cases hp : f.findLoadSegment (addrOf t.1).toNat t.2.length with
  | none => rw [hp] at hs; cases hs
  | some p =>
    rw [hp] at hro hs
    simp only [Option.map_some, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hro
    dsimp only at hs
    unfold File.findLoadSegment at hp
    have hm := List.mem_of_find?_eq_some hp
    have hc := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold sliceBytes at hs
    rw [ite_eq_left hc.2] at hs
    cases hs
    have hbyte : f.bytes.data[p.pOffset + ((addrOf t.1).toNat - p.pVaddr + i)]? = some t.2[i] := by
      have e := congrArg (·[i]?) hb
      simp only [ByteArray.data_extract, Array.getElem?_toList, Array.getElem?_extract,
        List.getElem?_eq_getElem hi] at e
      split at e
      · rw [← Nat.add_assoc]
        exact e
      · cases e
    have h := hL p hm hro.1 hro.2 _ (by omega) _ hbyte
    rw [show p.pVaddr + ((addrOf t.1).toNat - p.pVaddr + i) = (addrOf t.1).toNat + i by omega, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h

omit [Kraken.Labels] in
theorem mapped_of_bytes {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : Mapped d a bs.length := fun i hi ↦ by
  rw [h i hi]
  rfl

/-- The bytes at an offset of a table. -/
theorem bytes_in (hT : TablesIn f T) (hL : ReadOnlyLoaded f d) {l : Label} {o : Nat} {bs : List UInt8}
    (hin : bytesIn T l o bs = true) : BytesAt d (addrOf l + BitVec.ofNat 64 o) bs := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp hin
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  intro i hi
  have e : t.2[o + i]? = some bs[i] := by
    have e := congrArg (·[i]?) h
    rwa [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at e
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp e
  have := bytes_of_loaded hT hL ht (o + i) hlt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, e]

theorem mapped_in (hT : TablesIn f T) (hL : ReadOnlyLoaded f d) {l : Label} {n : Nat} (hin : sizeIn T l n = true) :
    Mapped d (addrOf l) n := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp hin
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨rfl, h⟩ := h
  exact fun i hi ↦ mapped_of_bytes (bytes_of_loaded hT hL ht) i (Nat.lt_of_lt_of_le hi h)

/-- **The static bytes of the objects in the file's read-only tables.** `ha`: the tables' alignments, facts of the
linked addresses. -/
theorem fileAt_plain (hT : TablesIn f T) (hL : ReadOnlyLoaded f d)
    (ha : ∀ t ∈ (I.plain T).tables, (addrOf t.1).toNat % tableAlign t.1 = 0) : FileAt (I.plain T) d where
  table t ht := by
    refine ⟨?_, ha t ht⟩
    have h := bytes_in hT hL (List.mem_filter.mp ht).2
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  part p hp := bytes_in hT hL (List.mem_filter.mp hp).2
  slot _ h := absurd h List.not_mem_nil
  jump _ h := absurd h List.not_mem_nil

/-- **They are data memory.** -/
theorem mapped_plain (hT : TablesIn f T) (hL : ReadOnlyLoaded f d) :
    ∀ r ∈ (I.plain T).readOnly, Mapped d r.1 r.2 := by
  intro r hr
  simp only [Image.readOnly, tableRegions, List.mem_append, List.mem_map] at hr
  rcases hr with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · have h := bytes_in hT hL (List.mem_filter.mp ht).2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact mapped_of_bytes h
  · exact mapped_of_bytes (bytes_in hT hL (List.mem_filter.mp hp).2)
  · exact absurd hs List.not_mem_nil
  · exact absurd hj List.not_mem_nil
  · exact mapped_in hT hL (List.mem_filter.mp hl).2

/-! ## The whole image, with the rest named -/

omit [Kraken.Labels] in
private theorem split_mem {α : Type _} {p : α → Bool} {l : List α} {x : α} (h : x ∈ l) :
    x ∈ l.filter p ∨ x ∈ l.filter fun y ↦ !p y := by
  cases e : p x with
  | true => exact .inl (List.mem_filter.mpr ⟨h, e⟩)
  | false => exact .inr (List.mem_filter.mpr ⟨h, by rw [e]; rfl⟩)

/-- **`FileAt I`**, from the file, the loader's rule and `FileAt` for the rest alone. -/
theorem fileAt_of_rest (hT : TablesIn f T) (hL : ReadOnlyLoaded f d)
    (ha : ∀ t ∈ (I.plain T).tables, (addrOf t.1).toNat % tableAlign t.1 = 0) (hr : FileAt (I.rest T) d) : FileAt I d :=
  have h := fileAt_plain hT hL ha
  { table := fun t ht ↦ (split_mem ht).elim (h.table t) (hr.table t)
    part := fun p hp ↦ (split_mem hp).elim (h.part p) (hr.part p)
    slot := hr.slot
    jump := hr.jump }

theorem readOnly_split {r : BitVec 64 × Nat} (h : r ∈ I.readOnly) :
    r ∈ (I.plain T).readOnly ∨ r ∈ (I.rest T).readOnly := by
  simp only [Image.readOnly, tableRegions, List.mem_append, List.mem_map] at h ⊢
  rcases h with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · exact (split_mem ht).imp (fun h ↦ .inl (.inl ⟨t, h, rfl⟩)) fun h ↦ .inl (.inl ⟨t, h, rfl⟩)
  · exact (split_mem hp).imp (fun h ↦ .inl (.inr ⟨p, h, rfl⟩)) fun h ↦ .inl (.inr ⟨p, h, rfl⟩)
  · exact .inr (.inr (.inl ⟨s, hs, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))
  · exact (split_mem hl).imp (fun h ↦ .inr (.inr (.inr ⟨l, h, rfl⟩))) fun h ↦ .inr (.inr (.inr ⟨l, h, rfl⟩))

/-- **The body of `ObjectsAt.held`**, and of `HeldApart.held` for the read-only objects: `hr` for the rest alone; `ho`,
that no object is the runtime's, the heap's or the call's, stays whole. -/
theorem held_of_rest (hT : TablesIn f T) (hL : ReadOnlyLoaded f m.dmem)
    (hr : ∀ r ∈ (I.rest T).readOnly, Mapped m.dmem r.1 r.2)
    (ho : ∀ r ∈ I.readOnly, ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q) :
    ∀ r ∈ I.readOnly, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q := fun r h ↦
  ⟨(readOnly_split (T := T) h).elim (mapped_plain hT hL r) (hr r), ho r h⟩

end

/-! ## The accepted file -/

/-- **An accepted file has the specification's read-only tables at their labels.** -/
theorem tablesIn_of_verify {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    {Lb Rf tp} (hok : verifyX64Elf spec bs lay = .ok ()) (hX : lay.structuralOkExt spec X = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ f, NativeRustc.Binary.Elf64.parse bs = .ok f ∧ TablesIn f spec.rodataSecs := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨f, hp, h⟩ := table_bytes hok
  refine ⟨f, hp, fun t ht ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨s, h1, h2, h3⟩ := h j hj
  have hlen : lay.rodataAddrs.length = spec.rodataSecs.length := by
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at hX
    exact hX.1.1.1.1.2
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [List.length_zip, hlen, hj]
  have hs : x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 (lay.rodataAddrs[j]'(by omega)) ∈
      lay.rawSectionsExt spec X :=
    List.mem_append_left X (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.getElem_mem hj', by simp [List.getElem_zip]⟩)))
  have e : (addrOf spec.rodataSecs[j].1).toNat = lay.rodataAddrs.getD j 0 := by
    rw [section_addr hX hs rfl]
    simp [x64RodataFlatSec, List.getD, show j < lay.rodataAddrs.length by omega]
  rw [e]
  exact ⟨h1, s, h2, h3⟩

end

#guard_axioms fileAt_plain
#guard_axioms mapped_plain
#guard_axioms fileAt_of_rest
#guard_axioms held_of_rest
#guard_axioms tablesIn_of_verify

end ProverAsm.Runtime.X64
