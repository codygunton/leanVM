import ProverAsm.Wave0.Cert.Fold
import ProverAsm.Wave0.Cert.Sym

/-!
# The checks of the data tables, on numbers

`Img` is what the checks need to know of the parsed file: its bytes are the tree's, each relocation writes 8 bytes, all at
`B` or above, a loader starts it, and it binds at once. Under it each trusted test of a range (`isReadOnly`,
`noRelasInRange`, `vaddrToSlice`, `resolveGotSlot`, `loaderSlotCheck`) has a form that reads the program headers, the
relocations and the tree alone.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

structure Img (elf : File) (t : NatTree) (n B : Nat) : Prop where
  bytes : elf.bytes = img t n
  width : ∀ r ∈ elf.relas, relaWidth elf.ehdr.eMachine elf.dynsym r = some 8
  above : ∀ r ∈ elf.relas, B ≤ r.offset
  dyn : (elf.ehdr.eType == ET_DYN) = true
  loader : elf.runsWithoutLoader = false
  now : elf.bindsNow = true

variable {elf : File} {t : NatTree} {n B : Nat}

theorem Img.lazy (h : Img elf t n B) : elf.lazyBindWords = [] := by
  unfold File.lazyBindWords
  rw [h.now]
  rfl

/-! ## Segments and slices -/

/-- `File.findLoadSegment`, on the program headers and the file's size. -/
def segOf (ph : List Phdr) (n va k : Nat) : Option Phdr :=
  (ph.filter fun p => p.pType == PT_LOAD).find? fun p => decide (p.pVaddr ≤ va) &&
    decide (va + k ≤ p.pVaddr + p.pFilesz) && decide (p.pOffset + (va - p.pVaddr) + k ≤ n)

theorem seg_eq (h : Img elf t n B) (va k : Nat) : elf.findLoadSegment va k = segOf elf.phdrs n va k := by
  unfold File.findLoadSegment segOf File.loadSegments
  rw [h.bytes, img_size]

/-- The file offset and the flags of a range. -/
def placeOf (ph : List Phdr) (n va k : Nat) : Option (Nat × UInt32) :=
  (segOf ph n va k).map fun p => (p.pOffset + (va - p.pVaddr), p.pFlags)

theorem place_facts (h : Img elf t n B) {va k o : Nat} {f : UInt32} (hp : placeOf elf.phdrs n va k = some (o, f)) :
    elf.vaddrFlags va k = some f ∧ ∃ s, elf.vaddrToSlice va k = some s ∧ sliceBytes (img t n) o k = some s := by
  unfold placeOf at hp
  obtain ⟨p, hs, hq⟩ := Option.map_eq_some_iff.mp hp
  cases hq
  have hn : p.pOffset + (va - p.pVaddr) + k ≤ n := by
    have := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  refine ⟨?_, (img t n).extract (p.pOffset + (va - p.pVaddr)) (p.pOffset + (va - p.pVaddr) + k), ?_, ?_⟩
  · unfold File.vaddrFlags
    rw [seg_eq h, hs]
    rfl
  · unfold File.vaddrToSlice
    rw [seg_eq h, hs]
    dsimp only
    rw [h.bytes]
    unfold sliceBytes
    exact ite_eq_left (by rw [img_size]; exact hn)
  · unfold sliceBytes
    exact ite_eq_left (by rw [img_size]; exact hn)

/-- The byte of the tree at `i`, as a number. -/
def byteK (t : NatTree) (i : Nat) : Nat := (t.get (i / 1024) >>> (8 * (i % 1024))) % 256

theorem byteK_eq (t : NatTree) (i : Nat) : (imgByte t i).toNat = byteK t i := by
  unfold imgByte byteK
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_mod _ _

/-- The tree holds `bs` from `o`. -/
def bytesOk (t : NatTree) : Nat → List UInt8 → Bool
  | _, [] => true
  | o, b :: bs => Nat.beq b.toNat (byteK t o) && bytesOk t (o + 1) bs

theorem bytesOk_holds : ∀ {bs : List UInt8} {o : Nat}, bytesOk t o bs = true → Holds (imgByte t) o bs
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, o, h, i, hi => by
    simp only [bytesOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [Nat.add_zero, List.getElem?_cons_zero]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [byteK_eq]
      exact Nat.eq_of_beq_eq_true h.1
    | succ i =>
      rw [List.getElem?_cons_succ, bytesOk_holds h.2 i (by simpa using hi)]
      congr 2
      omega

theorem slice_get {o k : Nat} {s : ByteArray} (hs : sliceBytes (img t n) o k = some s) :
    s.data.toList.length = k ∧ ∀ i < k, s.data.toList[i]? = some (imgByte t (o + i)) := by
  have hr := slice_rd hs
  have hsz : s.size = k := congrArg Rd.size hr
  refine ⟨hsz, fun i hi => ?_⟩
  have h1 : readU8 s i = (win t o k).u8 i := congrFun (congrArg Rd.u8 hr) i
  have hi' : i < s.size := by rw [hsz]; exact hi
  have h2 : (win t o k).u8 i = some (imgByte t (o + i)) := by
    unfold win rdOf
    dsimp only
    rw [show Nat.blt i k = true from Nat.blt_eq.mpr hi]
    rfl
  rw [h2, readU8_in hi'] at h1
  rw [← h1, List.getElem?_eq_getElem (by simpa using hi')]
  rfl

theorem slice_bytes {o k : Nat} {s : ByteArray} {bs : List UInt8} (hs : sliceBytes (img t n) o k = some s)
    (hb : bytesOk t o bs = true) (hk : bs.length = k) : s.data.toList = bs := by
  obtain ⟨h1, h2⟩ := slice_get hs
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [h2 i hi, bytesOk_holds hb i (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Relocations -/

/-- The relocation at `o` writes a byte of the `k` bytes from `a`. -/
def hits (a k o : Nat) : Bool := !(Nat.ble (o + 8) a || Nat.ble (a + k) o)

theorem hits_eq (h : Img elf t n B) {r : Rela} (hr : r ∈ elf.relas) (a k : Nat) :
    elf.relaTouches a k r = hits a k r.offset := by
  unfold File.relaTouches hits
  rw [h.width r hr]
  dsimp only
  rw [show decide (r.offset + 8 ≤ a ∨ a + k ≤ r.offset) = (Nat.ble (r.offset + 8) a || Nat.ble (a + k) r.offset) from by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]]

/-- No relocation touches the range: it ends at or before `B`, or none of them hits it. -/
def freeOf (rl : List Rela) (B a k : Nat) : Bool := Nat.ble (a + k) B || rl.all fun r => !hits a k r.offset

theorem free_eq (h : Img elf t n B) {a k : Nat} (hf : freeOf elf.relas B a k = true) : elf.noRelasInRange a k = true := by
  unfold File.noRelasInRange
  rw [List.all_eq_true]
  intro r hr
  rw [hits_eq h hr]
  unfold freeOf at hf
  rw [Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hf
  rcases hf with hf | hf
  · have := h.above r hr
    unfold hits
    rw [show Nat.ble (a + k) r.offset = true from Nat.ble_eq.mpr (by omega), Bool.or_true]
    rfl
  · exact hf r hr

theorem touch_filter (h : Img elf t n B) (a k : Nat) :
    elf.relas.filter (elf.relaTouches a k) = elf.relas.filter fun r => hits a k r.offset :=
  List.filter_congr fun _ hr => hits_eq h hr a k

/-- What the loader writes at `a`: the addend of the one relocation there, a relative one. -/
def relAt (rl : List Rela) (a : Nat) : Option Nat :=
  match rl.filter fun r => hits a 8 r.offset with
  | [r] => if Nat.beq r.offset a && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && !decide (r.addend < 0) then
      some r.addend.toBitVec.toNat else none
  | _ => none

theorem relAt_eq (h : Img elf t n B) {a v : Nat} (hv : relAt elf.relas a = some v) :
    ∃ r : Rela, elf.relas.filter (elf.relaTouches a 8) = [r] ∧ validateRelativeRela a r = .ok v := by
  rw [touch_filter h]
  unfold relAt at hv
  split at hv
  · rename_i r hr
    refine ⟨r, hr, ?_⟩
    split at hv
    · rename_i hc
      cases hv
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      have h1 : (r.offset != a) = false := by simpa using Nat.eq_of_beq_eq_true h1
      have h2 : (r.rType != R_X86_64_RELATIVE) = false := by simpa using h2
      have h3 : (r.symIdx != 0) = false := by simpa using h3
      unfold validateRelativeRela
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
    · cases hv
  · cases hv

/-- The `k` bytes from `a` are off `PT_DYNAMIC`. -/
def offDynamic (ph : List Phdr) (a k : Nat) : Bool :=
  !ph.any fun p => p.pType == PT_DYNAMIC && !decide (p.pVaddr + p.pMemsz ≤ a ∨ a + k ≤ p.pVaddr)

/-- The word at `a` holds `v` once the loader is done. -/
def slotOk (elf : File) (n a v : Nat) : Bool :=
  match placeOf elf.phdrs n a 8 with
  | none => false
  | some (_, f) => offDynamic elf.phdrs a 8 && ((f &&& PF_W) == 0 || elf.inRelro a 8) &&
      (match relAt elf.relas a with
        | some w => Nat.beq w v
        | none => false)

theorem slot_eq (h : Img elf t n B) {a v : Nat} (hs : slotOk elf n a v = true) : elf.resolveGotSlot a = .ok v := by
  unfold slotOk at hs
  split at hs
  · cases hs
  rename_i o f hp
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  split at h3
  swap
  · cases h3
  rename_i w hw
  obtain rfl := Nat.eq_of_beq_eq_true h3
  obtain ⟨r, hr, hv⟩ := relAt_eq h hw
  have hf := (place_facts h hp).1
  unfold offDynamic at h1
  rw [Bool.not_eq_true'] at h1
  unfold File.resolveGotSlot
  simp only [hf, h1, h.dyn, h.loader, h.lazy, List.any_nil, Bool.false_eq_true, ite_false, ite_true, bind, Except.bind]
  by_cases hW : (f &&& PF_W) = 0
  · simp only [hW, bne_self_eq_false, Bool.false_eq_true, ite_false, hr]
    exact hv
  · have h4 : elf.inRelro a 8 = true := by simpa [hW] using h2
    have h5 : ((f &&& PF_W) != 0) = true := by simpa using hW
    simp only [h5, h4, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hr]
    exact hv

/-- The slot that the loader fills with the symbol of the key `key` is `s`. -/
def loaderOk (elf : File) (ks : List SymK) (key s : Nat) : Bool :=
  match elf.relas.filter fun r => (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      (ks[r.symIdx.toNat]?.any fun k => Nat.beq k.key key) with
  | [r] => Nat.beq r.offset s && (ks[r.symIdx.toNat]?.any fun k => Nat.beq k.shndx 0) && r.addend == 0 &&
      (match elf.relas.filter fun r => hits s 8 r.offset with
        | [_] => true
        | _ => false) && offDynamic elf.phdrs s 8 && elf.inRelro s 8
  | _ => false

theorem loader_eq (h : Img elf t n B) {ks : List SymK} (hk : elf.dynsym.map symK = ks) {l : Label} {s : Nat}
    (hl : loaderOk elf ks (labelKey l) s = true) : elf.loaderSlotCheck l = .ok s := by
  subst hk
  have e : (elf.relas.filter fun r => (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
      (elf.dynsym[r.symIdx.toNat]?.any (·.nameBytes == l.toUTF8.data.toList))) =
      elf.relas.filter fun r => (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
        ((elf.dynsym.map symK)[r.symIdx.toNat]?.any fun k => Nat.beq k.key (labelKey l)) := by
    apply List.filter_congr
    intro r _
    congr 1
    rw [List.getElem?_map, Option.any_map]
    exact congrArg (fun f => elf.dynsym[r.symIdx.toNat]?.any f) (funext fun s => name_key s l)
  unfold loaderOk at hl
  split at hl
  swap
  · cases hl
  rename_i r hr
  rw [← e] at hr
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hl
  obtain rfl := Nat.eq_of_beq_eq_true h1
  split at h4
  swap
  · cases h4
  rename_i q hq
  rw [← touch_filter h] at hq
  have h2 : (elf.dynsym[r.symIdx.toNat]?.any (·.shndx == SHN_UNDEF)) = true := by
    rw [List.getElem?_map, Option.any_map] at h2
    rw [← h2]
    exact congrArg (fun f => elf.dynsym[r.symIdx.toNat]?.any f) (funext fun s => Bool.not_inj (shndx_key s))
  have h3 : (r.addend != 0) = false := by simpa using h3
  unfold offDynamic at h5
  rw [Bool.not_eq_true'] at h5
  unfold File.loaderSlotCheck
  simp only [hr, h2, h3, hq, h.now, h.loader, h5, h6, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
    pure, Except.pure]

end Wave0.Cert
