import ProverAsm.Wave0.Cert.Data
import ProverAsm.Wave0.Cert.Link

/-!
# The checker's four loops over the data

`verifyBytes_of`: the trusted `verifyX64ElfBytes` from its parts, with one test for each read-only table (`roPart`), each
relocated table (`relroOk`) and each static (`dataOk`). The three tests read the program headers, the relocations and the
tree; the lookups are arguments.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

variable {spec : X64ElfSpec} {elf : File} {t : NatTree} {n B : Nat}

/-! ## The read-only tables -/

/-- The bytes of a read-only table: in a readable segment that is neither written nor run, at the file's offset `a`, free of
relocations, below `B`. -/
def roPart (ph : List Phdr) (t : NatTree) (n B a : Nat) (bs : List UInt8) : Bool :=
  match placeOf ph n a bs.length with
  | none => false
  | some (o, f) => Nat.beq o a && (f &&& PF_R) != 0 && (f &&& PF_W) == 0 && (f &&& PF_X) == 0 && Nat.ble (a + bs.length) B &&
      bytesOk t a bs

theorem roPart_facts (h : Img elf t n B) {a : Nat} {bs : List UInt8} (hr : roPart elf.phdrs t n B a bs = true) :
    (∃ f, elf.vaddrFlags a bs.length = some f ∧ ((f &&& PF_R) != 0) = true ∧ ((f &&& PF_W) == 0) = true ∧
      ((f &&& PF_X) == 0) = true) ∧ elf.noRelasInRange a bs.length = true ∧
    (∃ s, elf.vaddrToSlice a bs.length = some s ∧ s.data.toList = bs) ∧ a + bs.length ≤ B ∧ Holds (imgByte t) a bs := by
  unfold roPart at hr
  split at hr
  · cases hr
  rename_i o f hp
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
  obtain rfl := Nat.eq_of_beq_eq_true h1
  obtain ⟨hf, s, hs, hs'⟩ := place_facts h hp
  refine ⟨⟨f, hf, h2, h3, h4⟩, free_eq h ?_, ⟨s, hs, slice_bytes hs' h6 rfl⟩, Nat.ble_eq.mp h5, bytesOk_holds h6⟩
  unfold freeOf
  rw [h5, Bool.true_or]

/-! ## The relocated tables -/

/-- One item of a relocated table at `off`, the table at `va`. -/
def itemOk (elf : File) (t : NatTree) (n B : Nat) (lk xt : Label → Option Nat) (ae : Label → Bool) (va off : Nat) :
    RelroItem → Bool
  | .bytes bs => freeOf elf.relas B off bs.length &&
      (match placeOf elf.phdrs n off bs.length with
        | some (o, _) => bytesOk t o bs
        | none => false)
  | .sym l =>
    match relAt elf.relas off with
    | none => false
    | some v => slotOk elf n off v &&
        (match lk l with
          | some a => Nat.beq v a
          | none => ae l && (match xt l with
              | some a => Nat.beq v a
              | none => true))
  | .rel32 l =>
    match lk l with
    | none => false
    | some a => freeOf elf.relas B off 4 &&
        (match placeOf elf.phdrs n off 4 with
          | some (o, _) => bytesOk t o (le32Bytes (BitVec.ofInt 32 ((a : Int) - va)))
          | none => false)

/-- The test `p` of each item at its offset. -/
def itemsOk (p : Nat → RelroItem → Bool) : Nat → List RelroItem → Bool
  | _, [] => true
  | off, i :: is => p off i && itemsOk p (off + i.size) is

def sizeOf (items : List RelroItem) : Nat := (items.map RelroItem.size).sum

def relroOk (elf : File) (t : NatTree) (n B : Nat) (lk xt : Label → Option Nat) (ae : Label → Bool) (va : Nat)
    (items : List RelroItem) : Bool :=
  match placeOf elf.phdrs n va (sizeOf items) with
  | none => false
  | some (_, f) => (f &&& PF_R) != 0 && (f &&& PF_X) == 0 && ((f &&& PF_W) == 0 || elf.inRelro va (sizeOf items)) &&
      itemsOk (itemOk elf t n B lk xt ae va) va items

theorem forIn_items {f : RelroItem → Nat → Except String (ForInStep Nat)} {p : Nat → RelroItem → Bool}
    (hf : ∀ i off, p off i = true → f i off = .ok (.yield (off + i.size))) : ∀ (items : List RelroItem) (off : Nat),
      itemsOk p off items = true → forIn items off f = .ok (off + sizeOf items)
  | [], off, _ => rfl
  | i :: is, off, h => by
    simp only [itemsOk, Bool.and_eq_true] at h
    rw [List.forIn_cons, hf i off h.1]
    change forIn is (off + i.size) f = _
    rw [forIn_items hf is _ h.2]
    simp [sizeOf, Nat.add_assoc]

theorem le32_length (w : BitVec 32) : (le32Bytes w).length = 4 := by simp [le32Bytes]

/-! ## The statics -/

/-- The bytes a static's range holds when the program starts, and the segment's flags. -/
def memOf (ph : List Phdr) (t : NatTree) (n va size : Nat) : Option (UInt32 × List UInt8) :=
  match (ph.filter fun p => p.pType == PT_LOAD).find? fun p => decide (p.pVaddr ≤ va) &&
      decide (va + size ≤ p.pVaddr + p.pMemsz) with
  | none => none
  | some p =>
    let k := min size (p.pVaddr + p.pFilesz - va)
    let o := p.pOffset + (va - p.pVaddr)
    if o + k ≤ n then some (p.pFlags, (List.range k).map (fun i => imgByte t (o + i)) ++ List.replicate (size - k) 0) else none

theorem mem_eq (h : Img elf t n B) {va size : Nat} {r : UInt32 × List UInt8} (hm : memOf elf.phdrs t n va size = some r) :
    loadedBytes elf va size = some r := by
  unfold memOf at hm
  unfold loadedBytes File.loadSegments
  split at hm
  · cases hm
  rename_i p hp
  rw [hp]
  dsimp only at hm
  split at hm
  swap
  · cases hm
  rename_i hn
  cases hm
  generalize hk : min size (p.pVaddr + p.pFilesz - va) = k at hn ⊢
  simp only [bind, Option.bind, hk, pure]
  by_cases h0 : k = 0
  · rw [ite_eq_left h0]
    subst h0
    rfl
  · rw [ite_eq_right h0]
    have hs : sliceBytes elf.bytes (p.pOffset + (va - p.pVaddr)) k = some ((img t n).extract
        (p.pOffset + (va - p.pVaddr)) (p.pOffset + (va - p.pVaddr) + k)) := by
      rw [h.bytes]
      unfold sliceBytes
      exact ite_eq_left (by rw [img_size]; exact hn)
    have hl : ((img t n).extract (p.pOffset + (va - p.pVaddr)) (p.pOffset + (va - p.pVaddr) + k)).data.toList =
        (List.range k).map fun i => imgByte t (p.pOffset + (va - p.pVaddr) + i) := by
      rw [h.bytes] at hs
      obtain ⟨h1, h2⟩ := slice_get hs
      apply List.ext_getElem?
      intro i
      by_cases hi : i < k
      · rw [h2 i hi, List.getElem?_map, List.getElem?_range hi]
        rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [hs, Option.map_some, hl]

/-- One item of the static `lbl` at `off`, the static at `va` with the memory `mem`. No static holds a relative word. -/
def dataItemOk (elf : File) (B : Nat) (lk : Label → Option Nat) (xa : Nat → Label → Option Nat) (mem : List UInt8)
    (va off : Nat) : RelroItem → Bool
  | .bytes bs => freeOf elf.relas B off bs.length && (mem.drop (off - va)).take bs.length == bs
  | .sym l =>
    match lk l <|> xa (off - va) l with
    | none => false
    | some a => (match relAt elf.relas off with
        | some v => Nat.beq v a
        | none => false)
  | .rel32 _ => false

def dataOk (elf : File) (t : NatTree) (n B : Nat) (lk : Label → Option Nat) (xa : Nat → Label → Option Nat) (va : Nat)
    (items : List RelroItem) : Bool :=
  match memOf elf.phdrs t n va (sizeOf items) with
  | none => false
  | some (f, mem) => (f &&& PF_R) != 0 && (f &&& PF_W) != 0 && (f &&& PF_X) == 0 &&
      !(elf.phdrs.any fun p => (p.pType == PT_GNU_RELRO || p.pType == PT_DYNAMIC) &&
        !decide (p.pVaddr + p.pMemsz ≤ va ∨ va + sizeOf items ≤ p.pVaddr)) &&
      itemsOk (dataItemOk elf B lk xa mem va) va items

/-! ## The whole check -/

theorem verifyBytes_of {bs : ByteArray} {lay : X64ElfLayout} {plt : List (Label × Nat)} {lk xt : Label → Option Nat}
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (h : Img elf t n B) (hhead : x64HeaderCheck spec elf = .ok ())
    (hplt : x64PltTable spec elf = .ok plt)
    (hlk : (fun l => ((lay.labelTable spec ++ plt).find? (fun p => p.1 == l)).map (·.2)) = lk)
    (hxt : elf.definedSymAddr? = xt)
    (hcode : x64CodeSecsCheck spec elf lay lk = .ok ()) (hcx : spec.checkExtTargets = true)
    (hext : x64ExtEdgesCheck spec elf lay = .ok ())
    (hro : ∀ x ∈ spec.rodataSecs.zip lay.rodataAddrs, roPart elf.phdrs t n B x.2 x.1.2 = true)
    (hrel : ∀ x ∈ spec.relroSecs.zip lay.relroAddrs, relroOk elf t n B lk xt spec.allowExt x.2 x.1.2 = true)
    (hdata : ∀ x ∈ spec.dataSecs.zip lay.dataAddrs, dataOk elf t n B lk (x64StaticExtAddr spec elf x.1.1) x.2 x.1.2 = true)
    (hgot : spec.gotSyms = []) (hev : x64GotEvidenceCheck spec elf lay = .ok ()) :
    verifyX64ElfBytes spec bs lay = .ok () := by
  have hlk' : ∀ l, ((lay.labelTable spec ++ plt).find? (fun p => p.1 == l)).map (·.2) = lk l := fun l => congrFun hlk l
  unfold verifyX64ElfBytes
  rw [hp]
  simp only [bind, Except.bind, hhead, hplt, hlk, hcode, hcx, hext, ite_true, hgot, List.forIn_nil, hev, pure, Except.pure]
  rw [forIn_ok, forIn_ok, forIn_ok]
  · -- the statics
    rintro ⟨⟨lbl, items⟩, va⟩ hx
    have hd := hdata _ hx
    unfold dataOk at hd
    split at hd
    · cases hd
    rename_i f mem hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hd
    have hm := mem_eq h hm
    unfold sizeOf at hm h4
    have h1 : ((f &&& PF_R) == 0) = false := by simpa using h1
    have h2 : ((f &&& PF_W) == 0) = false := by simpa using h2
    have h3 : ((f &&& PF_X) != 0) = false := by simpa using h3
    simp only [hm, h1, h2, h3, h4, h.lazy, List.any_nil, Bool.or_false, Bool.false_eq_true, ite_false]
    rw [forIn_items (p := dataItemOk elf B lk (x64StaticExtAddr spec elf lbl) mem va) ?_ items va h5]
    intro i off hi
    cases i with
    | bytes bs =>
      simp only [dataItemOk, Bool.and_eq_true] at hi
      have h1 := free_eq h hi.1
      have h2 : ((mem.drop (off - va)).take bs.length != bs) = false := by simpa [bne] using hi.2
      simp only [RelroItem.size, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
    | sym l =>
      simp only [dataItemOk] at hi
      split at hi
      · cases hi
      rename_i a ha
      split at hi
      swap
      · cases hi
      rename_i v hv
      obtain rfl := Nat.eq_of_beq_eq_true hi
      obtain ⟨r, hr, hv⟩ := relAt_eq h hv
      simp only [hlk', ha, hr, h.loader, hv, bne_self_eq_false, Bool.false_eq_true, ite_false, RelroItem.size]
    | rel32 l => cases hi
  · -- the relocated tables
    rintro ⟨⟨lbl, items⟩, va⟩ hx
    have hd := hrel _ hx
    unfold relroOk at hd
    split at hd
    · cases hd
    rename_i o f hm
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hd
    have hm := (place_facts h hm).1
    unfold sizeOf at hm h3
    have h1 : ((f &&& PF_R) == 0) = false := by simpa using h1
    have h2 : ((f &&& PF_X) != 0) = false := by simpa using h2
    have hloop : ∀ (g : RelroItem → Nat → Except String (ForInStep Nat)),
        (∀ i off, itemOk elf t n B lk xt spec.allowExt va off i = true → g i off = .ok (.yield (off + i.size))) →
        forIn items va g = .ok (va + sizeOf items) := fun g hg => forIn_items hg items va h5
    by_cases hW : (f &&& PF_W) = 0
    all_goals
      first
      | (have h6 : elf.inRelro va (List.map RelroItem.size items).sum = true := by simpa [hW] using h3
         have h7 : ((f &&& PF_W) != 0) = true := by simpa using hW
         simp only [hm, h1, h2, h6, h7, h.loader, h.lazy, List.any_nil, Bool.or_false, Bool.not_true, Bool.false_eq_true,
           ite_false, ite_true]
         rw [hloop])
      | (simp only [hm, h1, h2, hW, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ite_false]
         rw [hloop])
      intro i off hi
      cases i with
      | bytes bs =>
        simp only [itemOk, Bool.and_eq_true] at hi
        obtain ⟨h8, h9⟩ := hi
        split at h9
        swap
        · cases h9
        rename_i o' f' hq
        obtain ⟨-, s, hs, hs'⟩ := place_facts h hq
        simp only [free_eq h h8, hs, slice_bytes hs' h9 rfl, bne_self_eq_false, Bool.not_true, Bool.false_eq_true,
          ite_false, RelroItem.size]
      | sym l =>
        simp only [itemOk] at hi
        split at hi
        · cases hi
        rename_i v hv
        simp only [Bool.and_eq_true] at hi
        obtain ⟨h8, h9⟩ := hi
        simp only [slot_eq h h8, hlk']
        cases hl : lk l with
        | some a =>
          rw [hl] at h9
          obtain rfl := Nat.eq_of_beq_eq_true h9
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, RelroItem.size]
        | none =>
          rw [hl] at h9
          simp only [Bool.and_eq_true] at h9
          simp only [h9.1, Bool.not_true, Bool.false_eq_true, ite_false, hxt]
          have h10 := h9.2
          cases hx : xt l with
          | none => simp only [RelroItem.size]
          | some a =>
            rw [hx] at h10
            obtain rfl := Nat.eq_of_beq_eq_true h10
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, RelroItem.size]
      | rel32 l =>
        simp only [itemOk] at hi
        split at hi
        · cases hi
        rename_i a ha
        simp only [Bool.and_eq_true] at hi
        obtain ⟨h8, h9⟩ := hi
        split at h9
        swap
        · cases h9
        rename_i o' f' hq
        obtain ⟨-, s, hs, hs'⟩ := place_facts h hq
        simp only [hlk', ha, free_eq h h8, hs, slice_bytes hs' h9 (le32_length _), bne_self_eq_false, Bool.not_true,
          Bool.false_eq_true, ite_false, RelroItem.size]
  · -- the read-only tables
    rintro ⟨⟨lbl, bs'⟩, va⟩ hx
    obtain ⟨⟨f, hf, h1, h2, -⟩, h3, ⟨s, hs, hb⟩, -, -⟩ := roPart_facts h (hro _ hx)
    have hr : elf.isReadOnly va bs'.length = true := by
      unfold File.isReadOnly
      rw [hf]
      simp only [h1, h2, Bool.and_self]
    simp only [hr, h3, hs, hb, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ite_false]

end Wave0.Cert
