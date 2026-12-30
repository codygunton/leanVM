module

public import ProverAsm.Runtime.X64.LoadedBytes
import ProverAsm.Heavy

/-!
# The relocated words of the loaded image, from the file's relocations and one rule of the loader

`Image.slots` lists words of read-only objects that hold the address of a label: a vtable's methods, a table's pointers.

- `RelativeLoaded f d`: **the one hypothesis on the process.** For each `R_X86_64_RELATIVE` relocation of the file whose
  8 bytes are in `PT_GNU_RELRO` and that no other relocation touches, the memory `d` has the addend there. `d` is the
  model's memory at the file's own addresses. The process has the word `base + addend` at `base + offset`; the model's
  word is that value less the base.
- `slotOk f adr s`: the file has such a relocation for the listed word `s`, with the target's address as its addend.
  It is a check on the parsed file and the addresses `adr`, so it can be evaluated.
- `word_of_loaded`: then the word is in memory, its 8 bytes are data memory and do not wrap around.
- `Image.unrelocated f adr`: the image with only the words that have no such relocation. `fileAt_of_relocated` and
  `mapped_of_relocated` name them as what is left.

A word that the loader binds by a symbol (`GLOB_DAT`, `JUMP_SLOT`) does not pass `slotOk`: its value is the loader's
choice and no fact of the file.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (tableRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The loader's rule for relative relocations**, a hypothesis on the process: in a file that needs relocation
(`ET_DYN`), the 8 bytes of a relative relocation inside `PT_GNU_RELRO`, which no other relocation touches, hold its
addend. They are read-only after relocation, so they keep it until the entry. -/
def RelativeLoaded (f : File) (d : DataMem) : Prop :=
  f.ehdr.eType = ET_DYN → ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → r.symIdx = 0 → f.inRelro r.offset 8 = true →
    f.relas.filter (f.relaTouches r.offset 8) = [r] →
      WordAt d (BitVec.ofNat 64 r.offset) 8 r.addend.toBitVec.toNat

/-- **The file relocates the listed word `s` to its target's address**, for the addresses `adr` of the labels. -/
def slotOk (f : File) (adr : Label → Option Nat) (s : Label × Nat × Label) : Bool :=
  match adr s.1, adr s.2.2 with
  | some a, some b =>
    (match f.relas.filter (f.relaTouches (a + s.2.1) 8) with
      | [r] => r.offset == a + s.2.1 && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && r.addend.toBitVec.toNat == b
      | _ => false) &&
      f.ehdr.eType == ET_DYN && f.inRelro (a + s.2.1) 8 && decide (a + s.2.1 + 8 ≤ 2 ^ 64)
  | _, _ => false

/-- **The image with the words that the file does not relocate so**, and all its other objects. -/
def _root_.ProverAsm.Contract.Prove.EntryImage.Image.unrelocated (f : File) (adr : Label → Option Nat) (I : Image) :
    Image :=
  { I with slots := I.slots.filter fun s ↦ !slotOk f adr s }

end

public section

variable [Kraken.Labels] {f : File} {adr : Label → Option Nat} {d : DataMem} {I : Image}

/-- **A relocated word in memory.** `hadr`: the labels are at the addresses `adr` (`headAddr_addr` for a checked
layout). -/
theorem word_of_loaded (hL : RelativeLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
    {s : Label × Nat × Label} (h : slotOk f adr s = true) :
    WordAt d (addrOf s.1 + BitVec.ofNat 64 s.2.1) 8 (addrOf s.2.2).toNat ∧
      Mapped d (addrOf s.1 + BitVec.ofNat 64 s.2.1) 8 ∧ NoWrap (addrOf s.1 + BitVec.ofNat 64 s.2.1) 8 := by
  unfold slotOk at h
  split at h
  · next a b ha hb =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, ht⟩, hro⟩, hw⟩ := h
    split at h1
    · next r hr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨ho, hty⟩, hsy⟩, had⟩ := h1
      have hm : r ∈ f.relas := (List.mem_filter.mp (hr ▸ List.mem_singleton_self r)).1
      rw [← ho] at hr hro
      have hword := hL ht r hm hty hsy hro hr
      have ea := hadr _ _ ha
      have e : BitVec.ofNat 64 r.offset = addrOf s.1 + BitVec.ofNat 64 s.2.1 := by
        rw [ho, BitVec.ofNat_add, ← ea, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [e, had, ← hadr _ _ hb] at hword
      refine ⟨hword, hword.1, ?_⟩
      unfold NoWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, ea]
      omega
    · cases h1
  · cases h

/-- **`FileAt I`**, from the loader's rule and `FileAt` for the image without the relocated words. -/
theorem fileAt_of_relocated (hL : RelativeLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
    (hr : FileAt (I.unrelocated f adr) d) : FileAt I d where
  table := hr.table
  part := hr.part
  slot s hs := by
    cases h : slotOk f adr s with
    | true => exact (word_of_loaded hL hadr h).1
    | false => exact hr.slot s (List.mem_filter.mpr ⟨hs, by rw [h]; rfl⟩)
  jump := hr.jump

/-- **The read-only objects are data memory**, if those of the image without the relocated words are. -/
theorem mapped_of_relocated (hL : RelativeLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
    (hr : ∀ r ∈ (I.unrelocated f adr).readOnly, Mapped d r.1 r.2) : ∀ r ∈ I.readOnly, Mapped d r.1 r.2 := by
  intro r h
  have key : r ∈ (I.unrelocated f adr).readOnly ∨ Mapped d r.1 r.2 := by
    simp only [Image.readOnly, tableRegions, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨s, hs, rfl⟩ | h
    · exact .inl (.inl h)
    · cases e : slotOk f adr s with
      | true => exact .inr (word_of_loaded hL hadr e).2.1
      | false => exact .inl (.inr (.inl ⟨s, List.mem_filter.mpr ⟨hs, by rw [e]; rfl⟩, rfl⟩))
    · exact .inl (.inr (.inr h))
  exact key.elim (hr r) id

/-- **Both rules together**: `FileAt I` from the file's read-only tables, its relative relocations, the two rules, and
`FileAt` for what neither covers. -/
theorem fileAt_of_file {T : List (Label × List UInt8)} (hT : TablesIn f T) (hR : ReadOnlyLoaded f d)
    (hL : RelativeLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
    (ha : ∀ t ∈ (I.plain T).tables, (addrOf t.1).toNat % ProverAsm.Statement.tableAlign t.1 = 0)
    (hr : FileAt ((I.rest T).unrelocated f adr) d) : FileAt I d :=
  fileAt_of_rest hT hR ha (fileAt_of_relocated hL hadr hr)

end

#guard_axioms word_of_loaded
#guard_axioms fileAt_of_relocated
#guard_axioms mapped_of_relocated
#guard_axioms fileAt_of_file

end ProverAsm.Runtime.X64
