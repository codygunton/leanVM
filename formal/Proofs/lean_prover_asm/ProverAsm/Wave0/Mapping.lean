import ProverAsm.Wave0.Host
import ProverAsm.Wave0.Segments

/-!
# P.03: fixed mappings, library segments and binding targets

- `fixedMapping_of_vma`: `FixedMapping` from one captured VMA that covers the range, compared as a whole.
- `fixedMapping_sub`, `binding_of_segment`, `segment_of_binding`: the library clause of `P03` gives the mapping of each
  binding target that lies in an executable segment, and the target's mapping gives such a segment.
- `fixedMapping_slice`: on the prover's image a fixed mapping holds the bytes of the file's slice.
- `rodata_loaded`: so each read-only table is loaded with its pinned bytes.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.Binary.Elf64 NativeRustc.ElfWitness Wave0.Host
open ProverAsm.Statement.X64

/-- **A range inside a fixed mapping is one.** -/
theorem fixedMapping_sub {s : Snapshot} {obj : Dso} {va n va' n' : Nat} {exec : Bool}
    (h : FixedMapping s obj va n exec) (h1 : va ≤ va') (h2 : va' + n' ≤ va + n) : FixedMapping s obj va' n' exec := by
  intro i hi
  have e : va + (va' - va + i) = va' + i := by omega
  have e' : obj.base + va + (va' - va + i) = obj.base + va' + i := by omega
  have h := h (va' - va + i) (by omega)
  rw [e, e'] at h
  exact h

/-- **A fixed mapping from one VMA** that covers the range at the segment's file offset. -/
theorem fixedMapping_of_vma {s : Snapshot} {obj : Dso} {va n : Nat} {exec : Bool} {seg : Phdr} {m : Vma}
    (hseg : seg ∈ obj.phdrs) (hty : seg.pType = PT_LOAD) (hR : seg.pFlags &&& PF_R ≠ 0) (hW : seg.pFlags &&& PF_W = 0)
    (hX : seg.pFlags &&& PF_X ≠ 0 ↔ exec = true) (h1 : seg.pVaddr ≤ va) (h2 : va + n ≤ seg.pVaddr + seg.pFilesz)
    (hm : m ∈ s.maps) (h3 : m.address ≤ obj.base + va) (h4 : obj.base + va + n ≤ m.address + m.length)
    (hb : m.backing = obj.backing)
    (ho : m.fileOffset + (obj.base + va - m.address) = seg.pOffset + (va - seg.pVaddr))
    (hr : m.read = true) (hw : m.write = false) (hx : m.exec = exec)
    (hbytes : ∀ i < n, ∃ b, readU8 obj.bytes (seg.pOffset + (va - seg.pVaddr) + i) = some b ∧
      s.byteAt (obj.base + va + i) = some b)
    (hal : ∀ a ∈ s.maps, a.backing = m.backing → a.shared = true → a.write = true →
      a.fileOffset + a.length ≤ seg.pOffset + (va - seg.pVaddr) ∨
        seg.pOffset + (va - seg.pVaddr) + n ≤ a.fileOffset) : FixedMapping s obj va n exec := by
  intro i hi
  have e : seg.pOffset + (va + i - seg.pVaddr) = seg.pOffset + (va - seg.pVaddr) + i := by omega
  refine ⟨seg, hseg, hty, hR, hW, hX, by omega, by omega, m, hm, ⟨by omega, by omega⟩, hb, by omega, hr, hw, hx, ?_, ?_⟩
  · rw [e]
    exact hbytes i hi
  · intro a ha hab has haw hc
    have := hal a ha hab has haw
    omega

/-- **A binding target in an executable segment of its library is mapped**, by the library clause of `P03`. -/
theorem binding_of_segment {s : Snapshot} {lib : Dso} {target : Nat}
    (hlib : ∀ seg ∈ lib.phdrs, seg.pType = PT_LOAD → seg.pFlags &&& PF_X ≠ 0 →
      FixedMapping s lib seg.pVaddr seg.pFilesz true)
    (ht : ∃ seg ∈ lib.phdrs, seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_X ≠ 0 ∧ seg.pVaddr ≤ target ∧
      target < seg.pVaddr + seg.pFilesz) : FixedMapping s lib target 1 true := by
  obtain ⟨seg, hs, hty, hx, h1, h2⟩ := ht
  exact fixedMapping_sub (hlib seg hs hty hx) h1 (by omega)

/-- **A mapped binding target is in an executable segment** of its library's own program headers. -/
theorem segment_of_binding {s : Snapshot} {lib : Dso} {target : Nat} (h : FixedMapping s lib target 1 true) :
    ∃ seg ∈ lib.phdrs, seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_X ≠ 0 ∧ seg.pVaddr ≤ target ∧
      target < seg.pVaddr + seg.pFilesz := by
  obtain ⟨seg, hs, hty, -, -, hx, h1, h2, -⟩ := h 0 (by decide)
  exact ⟨seg, hs, hty, hx.mpr rfl, h1, h2⟩

/-- **The image's header clause**: what `P03` says of the image gives each decoding equation of `LoadHeaders`. -/
theorem image_headers {bs : ByteArray} {obj : Dso}
    (h : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      obj.bytes.data = bs.data ∧ obj.header = elf.ehdr ∧ obj.phdrs = elf.phdrs) :
    parseEhdr obj.bytes = .ok obj.header ∧
      obj.header.ePhoff + obj.header.ePhentsize * obj.header.ePhnum ≤ obj.bytes.size ∧
      parsePhdrsAux obj.bytes obj.header.ePhoff obj.header.ePhentsize obj.header.ePhnum 0 [] = .ok obj.phdrs := by
  obtain ⟨elf, hp, hb, hh, hph⟩ := h
  obtain ⟨e, h1, -, h3, h4⟩ := parse_headers hp
  have hbs : obj.bytes = elf.bytes := (ByteArray.ext hb).trans e.symm
  rw [hbs, hh, hph]
  exact ⟨h1, by rwa [Nat.mul_comm elf.ehdr.ePhentsize], h4⟩

/-- **A fixed mapping of the image holds the file's slice.** -/
theorem fixedMapping_slice {f : File} (hd : f.loadSegmentsDisjoint = true) {snap : Snapshot} {obj : Dso}
    (hb : obj.bytes = f.bytes) (hph : obj.phdrs = f.phdrs) {va n : Nat} {exec : Bool}
    (hF : FixedMapping snap obj va n exec) {s : ByteArray} (hs : f.vaddrToSlice va n = some s) :
    ∀ i < n, ∃ b, readU8 s i = some b ∧ snap.byteAt (obj.base + va + i) = some b := by
  intro i hi
  obtain ⟨seg, hseg, hty, -, -, -, h1, h2, -, -, -, -, -, -, -, -, ⟨b, hr, hat⟩, -⟩ := hF i hi
  obtain ⟨-, p, hp, p1, p2, pr⟩ := slice_segment hs
  have hm : seg ∈ f.loadSegments := by
    unfold File.loadSegments
    rw [List.mem_filter]
    exact ⟨hph ▸ hseg, by rw [hty]; rfl⟩
  have b1 := loadSegment_bounds hd hm
  have b2 := loadSegment_bounds hd hp
  have e : seg = p := loadSegments_unique hd hm hp (x := va + i) (by omega) (by omega) (by omega) (by omega)
  subst e
  exact ⟨b, by rw [pr i hi, ← hb]; exact hr, hat⟩

theorem readU8_toList (s : ByteArray) (i : Nat) : readU8 s i = s.data.toList[i]? := by
  by_cases h : i < s.size
  · rw [readU8_some h, Array.getElem?_toList]
    exact (Array.getElem?_eq_getElem h).symm
  · unfold readU8
    rw [dite_eq_right h, Array.getElem?_toList]
    exact (Array.getElem?_eq_none (Nat.not_lt.mp h)).symm

theorem zip_getD {α : Type} {l : List α} {m : List Nat} {t : α} {v : Nat} (h : (t, v) ∈ l.zip m) :
    ∃ j, ∃ hj : j < l.length, l[j] = t ∧ m.getD j 0 = v := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp h
  rw [List.length_zip] at hj
  rw [List.getElem_zip, Prod.mk.injEq] at e
  refine ⟨j, by omega, e.1, ?_⟩
  simpa [List.getD, show j < m.length by omega] using e.2

/-- **Each read-only table of the accepted image is loaded with its pinned bytes.** -/
theorem rodata_loaded {bs : ByteArray} {lay : X64ElfLayout} (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    {obj : Dso} (himg : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      obj.bytes.data = bs.data ∧ obj.header = elf.ehdr ∧ obj.phdrs = elf.phdrs) {snap : Snapshot}
    (hF : ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      FixedMapping snap obj v t.2.length false) :
    ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      ∀ i (hi : i < t.2.length), snap.byteAt (obj.base + v + i) = some t.2[i] := by
  intro t v ht i hi
  obtain ⟨elf, hp, hb, -, hph⟩ := himg
  obtain ⟨elf1, hp1, hd, -⟩ := verify_code hok
  obtain rfl : elf = elf1 := Except.ok.inj (hp.symm.trans hp1)
  obtain ⟨elf2, hp2, hall⟩ := verifyX64Elf_rodata hok
  obtain rfl : elf = elf2 := Except.ok.inj (hp.symm.trans hp2)
  have hF := hF t v ht
  obtain ⟨j, hj, rfl, rfl⟩ := zip_getD ht
  obtain ⟨-, -, -, ⟨s, hs, hl⟩, -⟩ := hall j hj
  have hbs : obj.bytes = elf.bytes := (ByteArray.ext hb).trans (parse_headers hp).1.symm
  obtain ⟨b, hr, hat⟩ := fixedMapping_slice hd hbs hph hF hs i hi
  rw [readU8_toList, hl, List.getElem?_eq_getElem hi] at hr
  rw [hat, hr]

end Wave0.LoadBind
